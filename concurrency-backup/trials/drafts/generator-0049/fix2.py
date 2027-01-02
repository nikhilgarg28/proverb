p='/tmp/gen49/ch.py'; s=open(p).read()
def r(a,b):
    global s
    assert s.count(a)==1,(s.count(a),a); s=s.replace(a,b)
r("""  found where a part of `A` or a part of `B` is needed. All that one call
  takes from `m` comes from one side of it. Only the two sides of another
  `Merged` entry may come from different sides of `m`. While one side is lent
  with `&mut`, all of `m` is lent. Afterwards nothing is known of the state of
  the other side.
""","""  found where a part of `A` or a part of `B` is needed. All that one call
  takes from `m` comes from one side of it. Only the two sides of another
  `Merged` entry may come from different sides of `m`. If both sides have
  what is needed first, it comes from `A`. Written out, the sides are the
  places `m.left` and `m.right`. While one side is lent with `&mut`, all of
  `m` is lent. Afterwards nothing is known of the state of the other side.
""")
r("""met by a run-time value, as a vector's need for its arena is, is met only while
that value is there: one that is declared after the vector is dropped before
it.""","""met by a run-time value, as a vector's need for its arena is, is met only while
that value is there: an allocator declared after the vector is dropped before
it.""")
open(p,'w').write(s)
