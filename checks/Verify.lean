module

import all TailsReview.Solution
import all TailProof
import all TailProof.Arithmetic.CycloEstimate
import all TailProof.Arithmetic.CycloMultiplicity
import all TailProof.Arithmetic.CycloOrder
import all TailProof.Arithmetic.CycloResidue
import all TailProof.Arithmetic.CycloRing
import all TailProof.Arithmetic.Diff
import all TailProof.Arithmetic.DiffBase
import all TailProof.Arithmetic.DiffFinal
import all TailProof.Arithmetic.DiffK
import all TailProof.Arithmetic.DiffPeriod
import all TailProof.Arithmetic.LogIndependent
import all TailProof.Arithmetic.LogMem
import all TailProof.Arithmetic.Prime
import all TailProof.Arithmetic.PrimeBounds
import all TailProof.Choice.Joint
import all TailProof.Choice.Select
import all TailProof.Choice.Support
import all TailProof.Mask
import all TailProof.Products.Basic
import all TailProof.Products.Floor
import all TailProof.Products.Function
import all TailProof.Products.FunctionOrbit
import all TailProof.Products.FunctionRoots
import all TailProof.Products.Norm
import all TailProof.Products.NormDescent
import all TailProof.Products.Orbit
import all TailProof.Products.OrbitCut
import all TailProof.Products.OrbitExamples
import all TailProof.Products.OrbitFormula
import all TailProof.Products.Value
import all TailProof.Products.ValueApprox
import all TailProof.Products.ValueDimension
import all TailProof.Products.ValueEstimate
import all TailProof.Products.ValueLinear
import all TailProof.Coefficients.Basic
import all TailProof.Coefficients.Boundary
import all TailProof.Coefficients.Decomposition
import all TailProof.Coefficients.Final
import all TailProof.Coefficients.Primes
import all TailProof.Coefficients.Roots
import all TailProof.Coefficients.Triangular
import all TailProof.Deficit.Disjoint
import all TailProof.Deficit.Growing
import all TailProof.Deficit.Rank
import all TailProof.Deficit.Schedule
import all TailProof.Deficit.Sharp
import all TailProof.Deficit.Split
import all TailProof.Deficit.Stabilization
import all TailProof.Deficit.Stable
import all TailProof.Deficit.Total
import all TailProof.Deficit.Triangular
import all TailProof.Five.Final
import all TailProof.Five.Pair
import all TailProof.Five.Triple
import all TailProof.Norm.Log
import all TailProof.Norm.Root
import all TailProof.Norm.Value
import all TailProof.Optimal.Bound
import all TailProof.Optimal.Compact
import all TailProof.Optimal.Exact
import all TailProof.Optimal.Finite
import all TailProof.Optimal.Growing
import all TailProof.Optimal.Matroid
import all TailProof.Optimal.Protected
import all TailProof.Optimal.Rank
import all TailProof.Ordered.Basic
import all TailProof.Ordered.Final
import all TailProof.Ordered.Rays
import all TailProof.Ordered.Select
import all TailProof.Products.Comparisons
import all TailProof.Protected.Examples
import all TailProof.Protected.Matroid
import Lean

/-! Audit every declaration contributed by this package in the import closure.
Private imports expose the proof bodies. The closure is traced independently from the solution. -/

open Lean

run_cmd do
  let env ← getEnv
  let mut reachable : NameSet := {}
  reachable := reachable.insert `TailsReview.Solution
  for (name, md) in (env.header.moduleNames.zip env.header.moduleData).reverse do
    if reachable.contains name then
      for dep in md.imports do reachable := reachable.insert dep.module
  let mut decls : NameMap Name := {}
  let mut visible : NameSet := {}
  let mut mods : NameSet := {}
  let mut n : Nat := 0
  let mut t : Nat := 0
  let mut allAxioms : NameSet := {}
  for modName in env.header.moduleNames, md in env.header.moduleData do
    if modName == `TailsReview.Challenge then throwError "Challenge entered the proof closure"
    unless (`TailProof).isPrefixOf modName || (`TailsReview).isPrefixOf modName do continue
    unless reachable.contains modName do
      logError m!"Audited module is disconnected from the solution: {modName}"
    mods := mods.insert modName
    for ci in md.constants do
      let name := ci.name
      let axs ← collectAxioms name
      for a in axs do
        allAxioms := allAxioms.insert a
        unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
          logError m!"Disallowed dependency {a} in {name}"
      n := n + 1
      decls := decls.insert name modName
      if ci.isTheorem then t := t + 1
      unless name.isInternal || isPrivateName name do
        visible := visible.insert name
      logInfo m!"AXIOMS {modName} {name} {axs}"
  if t == 0 then throwError "No project theorem was audited"
  logInfo m!"Audited {n} declarations including {t} theorems, using {allAxioms.toArray}"
  let files ← System.FilePath.walkDir "TailProof"
  for path in files do
    if path.extension == some "lean" then
      let modName := ((path.withExtension "").toString.replace "/" ".").toName
      unless mods.contains modName do logError m!"Module absent from proof closure: {modName}"
  let claims := (← IO.FS.readFile "checks/Claims.tsv").splitOn "\n"
  let tex ← IO.FS.readFile "paper/main.tex"
  let mut mapped : NameSet := {}
  let mut ids : List String := []
  let mut labels : List String := []
  for row in claims.drop 1 do
    if row.isEmpty then continue
    let [id, label, name, path, statement] := row.splitOn "\t" | throwError "Malformed claim record {row}"
    ids := id :: ids
    labels := label :: labels
    unless tex.contains ("\\label{" ++ label ++ "}") do logError m!"Absent label {id} {label}"
    if name == "pending" then
      logError m!"Open claim {id} {label}"
      continue
    if statement.isEmpty then logError m!"No statement for {name}"
    let some modName := decls.find? name.toName | logError m!"Missing declaration {id} {name}"
    unless (modName.toString.replace "." "/" ++ ".lean") == path do
      logError m!"File mismatch: {name} belongs to {modName}, recorded {path}"
    if mapped.contains name.toName then logError m!"Duplicate declaration {name}"
    mapped := mapped.insert name.toName
  for id in ["FLOOR", "MEM", "PRIME", "LOG", "LOGMEM", "DIFFK", "DIFF",
      "FUNC", "VALUE", "SELECT", "RETAIN", "JOINT", "TIME", "SUPPORT",
      "NORM", "FIELDS", "ORDER", "GROWING", "FIVE", "OPTIMAL", "PROTECT",
      "DEFICIT", "STABLE"] do
    unless ids.contains id do logError m!"Incomplete inventory: {id}"
  for part in (tex.splitOn "\\label{").drop 1 do
    let label := ((part.splitOn "}").headD "")
    unless label.startsWith "sec:" || labels.contains label do
      logError m!"Unmapped paper label {label}"
  for name in visible.toArray do
    if mapped.contains name then continue
    -- Generated reduction and simplification lemmas belong to their parent definition.
    let generated := name.toString.contains ".eq_" || name.toString.endsWith ".congr_simp"
    if generated && mapped.contains name.getPrefix then continue
    logError m!"Unmapped declaration {name}"
  logInfo m!"Mapped {mapped.toArray.size} declarations across {ids.eraseDups.length} groups"
