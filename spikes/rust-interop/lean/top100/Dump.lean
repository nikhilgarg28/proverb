import Bridge
import SurveyData
open Bridge Survey
#eval do
  let E' := { E with caps := Caps.all }
  let mut out : String := ""
  for ((c, f, ps, r, k) : String × String × List RTy × RTy × String) in rows do
    match mapFn E' 400 (k.endsWith " unsafe") false ps r with
    | .ok _ => pure ()
    | .error e => out := out ++ s!"{c}\t{f}\t{k}\t{(repr e).pretty 100000}\t{(repr ps).pretty 100000} -> {(repr r).pretty 100000}\n"
  IO.FS.writeFile "refusals.tsv" out
  let mut tout : String := ""
  for ((c, nm, tid, _) : String × String × Nat × Bool) in traitRows do
    match E'.trait tid with
    | none => tout := tout ++ s!"{c}\t{nm}\tnot surveyed\n"
    | some T =>
      match implementable E' 4000 tid with
      | .ok _ => tout := tout ++ s!"{c}\t{nm}\tok\n"
      | .error e => tout := tout ++ s!"{c}\t{nm}\t{(repr e).pretty 100000}\n"
  IO.FS.writeFile "traits.tsv" tout
