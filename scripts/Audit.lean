import Flatness
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env ← getEnv
  let selected := env.header.moduleNames.map fun m =>
    [`Flatness, `OAI.Analysis.Mahler, `CslibFrontier, `TS, `TSBridge,
      `Catlin, `CConvexGromov].any fun p => p.isPrefixOf m
  let mut count : Nat := 0
  let mut total : Nat := 0
  for (n, info) in env.constants do
    let some i := env.getModuleIdxFor? n | continue
    unless selected[i.toNat]! do continue
    if info.isAxiom then throwError "Axiom declared in project module: {n}"
    let axioms ← collectAxioms n
    for a in axioms do
      unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "Unexpected axiom {a} in {n}"
    total := total + 1
    if info.isTheorem then count := count + 1
  if count == 0 then throwError "No Flatness theorems imported"
  logInfo m!"Checked {total} declarations in Flatness and vendored modules, including {count} theorem declarations."

-- These applications fail if an analytic hypothesis is added to a public result.
open Flatness Real Filter Asymptotics in
example : (C_KL =Θ[atTop] (fun n : ℕ => log (2 * n : ℝ))) ∧
    (Flt =Θ[atTop] (fun n : ℕ => (n : ℝ))) := Elementary.growth

open Flatness Flatness.LRR Real in
example {n : ℕ} (hn : 0 < n) (B : BasisMap n) {K : Set (Space n)} (hK : ConvexBody K) :
    R_star B K ≤ mu B K ∧
    mu B K ≤ 3 * exp 1 ^ 2 * rankSum n (fun d =>
      R_d B K d / (d.factorial : ℝ) ^ (d : ℝ)⁻¹) :=
  LRR.rank hn B hK

open Flatness Flatness.LRR Real in
example {n : ℕ} (hn : 0 < n) (B : BasisMap n) {K : Set (Space n)} (hK : ConvexBody K)
    (hf : LatticeFree B K) : width B K ≤ 24 * exp 1 ^ 2 / π * n :=
  LRR.flatness hn B hK hf

open Flatness Real in
example {n : ℕ} (hn : 0 < n) :
    ((harmonic n : ℝ) ≤ C_KL n ∧ C_KL n ≤ 3 * exp 1 ^ 3 * (harmonic n : ℝ)) ∧
    ((n : ℝ) ≤ Flt n ∧ Flt n ≤ 24 * exp 1 ^ 2 / π * n) :=
  Elementary.unconditional hn

#check Flatness.Local.slice_estimate
#check Flatness.division_estimate
#check Flatness.extension_estimate
#check Flatness.local_data
#print axioms Flatness.Weighted.hormander_scalar
#print axioms Catlin.Cited.w9Hormander_zero_deg
#print axioms Flatness.local_data
#check Flatness.LRR.basis_exists
#check Flatness.LRR.mu_attained
#check Flatness.LRR.width_attained
#check Flatness.LRR.profile_eq
#check Flatness.LRR.rank
#check Flatness.LRR.subspace
#check Flatness.LRR.flatness
#check Flatness.LRR.constants
#check Flatness.LRR.growth
#print axioms Flatness.LRR.rank
#print axioms Flatness.LRR.constants
#print axioms Flatness.LRR.growth
#check Flatness.Local.closedTest_iff
#check Flatness.Local.nullLoci
#check Flatness.Local.zeroThreshold_prime
#check Flatness.Local.order_cost
#check Flatness.Local.HasDimension.drop
#check Flatness.Local.Stage.maximal_time
#check Flatness.Local.frequency_interval
#check Flatness.Local.SliceEstimate.coefficient
#check Flatness.Local.ball_tables
#check Flatness.Local.damping
#print axioms Flatness.Local.ball_tables
#print axioms Flatness.Local.damping
#check Flatness.Local.split_of_disc
#check Flatness.Local.avoid_of_integrals
#check Flatness.Local.coordinate_minor
#check Flatness.Local.Position.cap
#check Flatness.Local.Coordinates.at_dimension
#check Flatness.Local.EuclideanDivision.of_layer
#check Flatness.Local.jet_size
#check Flatness.Local.specialize
#check Flatness.Local.Projection.vanishing
#check Flatness.Local.History.envelope
#check Flatness.Local.Failure.isolate
#check Flatness.Local.ExtensionEstimate.torus
#check Flatness.Local.finite_mode
#check Flatness.mode_mem
#check Flatness.subspace_lower
#check Flatness.classic_lower
#check Flatness.subspace_growth_lower
#check Flatness.classic_growth_lower
#print axioms Flatness.subspace_growth_lower
#print axioms Flatness.classic_growth_lower
#check Flatness.harmonic_le_C_KL
#check Flatness.dimension_le_Flt
#check Flatness.C_KL_le_finiteBound
#check Flatness.Flt_le_finiteBound
#check Flatness.volume_product
#print axioms Flatness.harmonic_le_C_KL
#print axioms Flatness.dimension_le_Flt
#print axioms Flatness.volume_product
#check Flatness.rank_bound
#check Flatness.subspace_growth
#check Flatness.classic_growth
#check Flatness.Elementary.unconditional
#print axioms Flatness.Elementary.unconditional
#check Flatness.Elementary.rank
#check Flatness.Elementary.growth
#print axioms Flatness.Elementary.rank
#print axioms Flatness.Elementary.growth
#print axioms Flatness.subspace_growth
#print axioms Flatness.classic_growth
