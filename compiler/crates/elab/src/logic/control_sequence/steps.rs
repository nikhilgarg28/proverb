//! Borrowed views keep ordinary and loop-aware proof plans on one source
//! controller without cloning their telescope metadata.
use proverb_core::proof_kernel::Term;
use proverb_core::typed_postcondition::{control, loops::trace};
use std::collections::{VecDeque, vec_deque};
use std::slice;

#[derive(Clone, Copy)]
pub(super) enum Steps<'a> {
    Plain(&'a [control::Step]),
    Loops(&'a VecDeque<trace::Step>),
}
pub(super) enum Step<'a> {
    Point(&'a control::Boundary, &'a control::PointState),
    Intro(&'a control::Binder),
    ResourceRequirement(&'a str, &'a Term),
    Split(Steps<'a>, Steps<'a>),
    Goal(&'a Term),
    Loop {
        cutpoint: &'a trace::Cutpoint,
        head_binders: &'a [control::Binder],
        body: Steps<'a>,
    },
    Jump {
        jump: &'a trace::Jump,
        continuation: Option<Steps<'a>>,
    },
}
pub(super) enum Iter<'a> {
    Plain(slice::Iter<'a, control::Step>),
    Loops(vec_deque::Iter<'a, trace::Step>),
}
impl<'a> Steps<'a> {
    pub fn iter(self) -> Iter<'a> {
        match self {
            Self::Plain(steps) => Iter::Plain(steps.iter()),
            Self::Loops(steps) => Iter::Loops(steps.iter()),
        }
    }
}
impl<'a> Iterator for Iter<'a> {
    type Item = Step<'a>;
    fn next(&mut self) -> Option<Self::Item> {
        Some(match self {
            Self::Plain(steps) => match steps.next()? {
                control::Step::Point(at, state) => Step::Point(at, state),
                control::Step::Intro(binder) => Step::Intro(binder),
                control::Step::ResourceRequirement(site, goal) => {
                    Step::ResourceRequirement(site, goal)
                }
                control::Step::Split(a, b) => Step::Split(Steps::Plain(a), Steps::Plain(b)),
                control::Step::Goal(goal) => Step::Goal(goal),
            },
            Self::Loops(steps) => match steps.next()? {
                trace::Step::Point(point) => Step::Point(&point.boundary, &point.state),
                trace::Step::Intro(binder) => Step::Intro(binder),
                trace::Step::ResourceRequirement(site, goal) => {
                    Step::ResourceRequirement(site, goal)
                }
                trace::Step::Split(a, b) => Step::Split(Steps::Loops(a), Steps::Loops(b)),
                trace::Step::Goal(goal) => Step::Goal(goal),
                trace::Step::Loop {
                    cutpoint,
                    head_binders,
                    body,
                } => Step::Loop {
                    cutpoint,
                    head_binders,
                    body: Steps::Loops(body),
                },
                trace::Step::Jump { jump, continuation } => Step::Jump {
                    jump,
                    continuation: continuation.as_ref().map(Steps::Loops),
                },
            },
        })
    }
}
