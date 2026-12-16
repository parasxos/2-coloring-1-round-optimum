import Lean
open Lean

/-!
Compares the statements of `ComparatorChallenges/ExactOptimum.lean` with those
proved in `Solution/ExactOptimum.lean`, and lists the axioms of the proofs.

Run from `Formal/`, after the project is built, with `LEAN_PATH` as `recheck.py`
sets it:

    lean --run ComparatorChallenges/compare.lean

This is a plain comparison of the elaborated statements. It has no sandbox and
does not replay the proofs. `python3 recheck.py --only-fresh` replays the proof
of the theorems these three statements are derived from.
-/

def theoremNames : List Name :=
  [`Colouring.Challenge.exact_optimum, `Colouring.Challenge.parameters_exist,
   `Colouring.Challenge.attained]

def permitted : List Name := [``propext, ``Quot.sound, ``Classical.choice]

def isLibrary (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    [`Mathlib, `Init, `Std, `Lean, `Batteries, `Aesop, `Qq, `ProofWidgets, `Plausible,
     `ImportGraph, `LeanSearchClient, `Cli].contains m.getRoot
  | none => false

/-- Project constants that a statement depends on, through types and definition bodies. -/
partial def projectDeps (env : Environment) (start : Array Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo := start
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n || isLibrary env n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let mut used := ci.type.getUsedConstants
    match ci with
    | .defnInfo d => used := used ++ d.value.getUsedConstants
    | .inductInfo d => used := used ++ d.ctors.toArray
    | _ => pure ()
    todo := todo ++ used
  return seen

def main : IO UInt32 := do
  initSearchPath (← findSysroot)
  let challenge ← importModules #[{ module := `ComparatorChallenges.ExactOptimum }] {}
  let solution ← importModules #[{ module := `Solution.ExactOptimum }] {}
  let mut ok := true
  for n in theoremNames do
    let some c := challenge.find? n | throw <| IO.userError s!"{n} missing in the challenge"
    let some s := solution.find? n | throw <| IO.userError s!"{n} missing in the solution"
    unless s matches .thmInfo _ do
      ok := false
      IO.println s!"FAIL {n}: not a theorem in the solution"
    if c.type == s.type && c.levelParams == s.levelParams then
      IO.println s!"same statement: {n}"
    else
      ok := false
      IO.println s!"FAIL {n}: the statements differ"
    let deps := projectDeps challenge c.type.getUsedConstants
    for d in deps.toList do
      let some dc := challenge.find? d | continue
      match solution.find? d with
      | some ds =>
        unless dc.type == ds.type && dc.value?.isSome == ds.value?.isSome
            && (dc.value?.getD default) == (ds.value?.getD default) do
          ok := false
          IO.println s!"FAIL {n}: {d} is defined differently in the solution"
      | none =>
        ok := false
        IO.println s!"FAIL {n}: {d} missing in the solution"
    IO.println s!"  project definitions in the statement: {deps.toList.map toString |>.mergeSort}"
    let (axioms, _) ← (Lean.collectAxioms n : CoreM _).toIO
      { fileName := "<compare>", fileMap := default } { env := solution }
    let extra := axioms.toList.filter (!permitted.contains ·)
    IO.println s!"  axioms: {axioms.toList.map toString |>.mergeSort}"
    unless extra.isEmpty do
      ok := false
      IO.println s!"FAIL {n}: axioms outside the permitted list: {extra}"
  IO.println (if ok then "PASS" else "FAIL")
  return (if ok then 0 else 1)
