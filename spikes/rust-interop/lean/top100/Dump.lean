import Bridge
import SurveyData
open Bridge Survey
#eval do
  let E' := { E with caps := Caps.all }
  let mut out : String := ""
  for (x : Row) in rows do
    match mapFn E' 400 (x.kind.endsWith " unsafe") false x.info x.ps x.ret with
    | .ok _ => pure ()
    | .error e =>
      let rs := resolveSig 400 x.info x.ps x.ret
      out := out ++ s!"{x.crate_}\t{x.name}\t{x.kind}\t{(repr e).pretty 100000}\t{(repr rs.1).pretty 100000} -> {(repr rs.2).pretty 100000}\n"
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
