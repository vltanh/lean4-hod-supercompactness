module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the library and for the Solution, so that the proofs are
-- visible (the module system hides them from a plain `import`), but none for the Challenge, which
-- holds a copy of the definitions. Generate the lines with
--   { find HODSupercompactness -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | LC_ALL=C sort
import all HODSupercompactness.ClubSequences
import all HODSupercompactness.Defs
import all HODSupercompactness.HODOrder
import all HODSupercompactness.Homogeneity
import all HODSupercompactness.Solution

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every formalized result of the paper, this prints the axioms it depends on. It then checks every
declaration of the library and of the Solution. The run fails if any of them depends on an axiom
other than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`).

It also writes the route of every result to `.lake/route_deps.tsv`: the other results of the paper
that its proof uses, found by following the proof through the library's helper lemmas and stopping
at results of the paper, together with the TeX label that the result's docstring names in backticks.
`route_check.py` compares these routes with the results that the paper's proofs cite.
-/

open Lean Elab Command

namespace Audit

/-- The formalized results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("Self-inverse automorphisms are dense embeddings", ``SetModel.IsSelfInv.isDenseEmb),
   ("Images of generic filters, first part", ``SetModel.IsSelfInv.preimage_eq),
   ("Images of generic filters, second part", ``SetModel.IsSelfInv.isGen),
   ("Homogeneity", ``SetModel.IsHomog.forces_iff),
   ("HOD of a homogeneous extension", ``SetModel.IsHomog.hod_subset),
   ("Disjoint clubs", ``SetModel.NowhereStat.exists_clubs)]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the library or the Solution, but not the Challenge. -/
meta def isLibraryModule (m : Name) : Bool :=
  (`HODSupercompactness).isPrefixOf m && m != `HODSupercompactness.Challenge

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The results of the paper that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of results of the paper themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no comma: the candidates for its TeX label.
Labels of this paper contain spaces. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (· == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut rows : Array String := #["| Result | Lean | Axioms |", "| --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    rows := rows.push s!"| {label} | `{n}` | {", ".intercalate (axs.toList.map toString)} |"
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
