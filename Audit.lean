import Schinzel
import Lean.Util.CollectAxioms

/-! Check the transitive axiom dependencies exported by every project module. -/

#print axioms Schinzel.finite_rule_one
#print axioms Schinzel.theoremA_one
#print axioms Schinzel.theoremA_onLine
#print axioms Schinzel.theoremA_of_inputs
#print axioms Schinzel.commonZeros_plane
#print axioms Schinzel.binomial_power_criterion
#print axioms Schinzel.irreducible_expand_iff_tests
#print axioms Schinzel.finite_power_test
#print axioms Schinzel.theoremA_of_covers
#print axioms Schinzel.theoremA_plane_of_inputs
#print axioms Schinzel.Witt.no_six_variable_transfer
#print axioms Schinzel.Witt.Places.asymmetric_of_approximation
#print axioms Schinzel.Witt.no_witt_chain₂
#print axioms Schinzel.Witt.asymmetric_height
#print axioms Schinzel.Grid.degree_via_covers
#print axioms Schinzel.Smith.Diagonal.second_independent
#print axioms Schinzel.fullRank_reduction

#print axioms Schinzel.geometric_concentration
#print axioms Schinzel.countComparison_second
#print axioms Schinzel.theoremA_of_lines
#print axioms Schinzel.theoremA_plane_of_line
#print axioms Schinzel.Witt.avoiding_denominator

#print axioms Schinzel.stableAlong_residue_test
#print axioms Schinzel.exists_torsion_detector
#print axioms Schinzel.common_degree_lt
#print axioms Schinzel.FullRank.core_width
#print axioms Schinzel.outside_not_associated
#print axioms Schinzel.finite_rule_of_line
#print axioms Schinzel.theoremA_of_lines_only
#print axioms Schinzel.theoremA_of_covers_only

#print axioms Schinzel.finite_stable_factors
#print axioms Schinzel.StableFactors.induces_iff
#print axioms Schinzel.torsion_degree_bound
#print axioms Schinzel.theoremA_of_vertex_eisenstein
#print axioms Schinzel.exists_strip_test_scaled
#print axioms Schinzel.exists_transferred_test_line
#print axioms Schinzel.Witt.ArithmeticPlaces.rational_approximation
#print axioms Schinzel.Witt.ArithmeticPlaces.asymmetric
#print axioms Schinzel.lineTheorem_iff_primitiveScaleTests
#print axioms Schinzel.root_prime_dvd_modulus
#print axioms Schinzel.uniform_of_nontorsion_ratio
#print axioms Schinzel.lineTheorem_iff_primitive_and_torsion
#print axioms Schinzel.theoremA_of_primitive_and_torsion

#print axioms Schinzel.FullRank.nonTorsion
#print axioms Schinzel.theoremA_all_iff_lines
#print axioms Schinzel.theoremA_all_iff_primitive_and_torsion

#print axioms Schinzel.integral_cutoff
#print axioms Schinzel.large_prime_shape
#print axioms Schinzel.torsion_bound_of_not_absolute
#print axioms Schinzel.prod_embeddings_eq_relative
#print axioms Schinzel.normPolynomial_bound
#print axioms Schinzel.norm_power_root
#print axioms Schinzel.integral_eval_div_prime
#print axioms Schinzel.sparse_norm_bound
#print axioms Schinzel.uniform_core_prime_bound
#print axioms Schinzel.uniform_root_bound
#print axioms Schinzel.lineTheorem_iff_primitive
#print axioms Schinzel.theoremA_of_primitive
#print axioms Schinzel.theoremA_all_iff_primitive
#print axioms Schinzel.theoremA_iff_primitive_ranks
#print axioms Schinzel.theoremA_iff_primitive_stability
#print axioms Schinzel.theoremA_iff_primitive_factorization
#print axioms Schinzel.TheoremA.lower
#print axioms Schinzel.stableAlong_extend_iff
#print axioms Schinzel.primitive_lifts
#print axioms Schinzel.theoremA_plane_iff_primitive
#print axioms Schinzel.theoremA_plane_nonreciprocal
#print axioms Schinzel.theoremA_plane_cm_nonreciprocal
#print axioms Schinzel.theoremA_plane_normDisjoint
#print axioms Schinzel.theoremA_plane_of_ratios
#print axioms Schinzel.theoremA_plane_of_no_involution
#print axioms Schinzel.FlipLines.dominant_factor
#print axioms Schinzel.FlipLines.short_criterion
#print axioms Schinzel.theoremA_all_iff_no_short
#print axioms Schinzel.theoremA_plane_iff_primitive_norm
#print axioms Schinzel.theoremA_plane_cm_iff_primitive_reciprocal
#print axioms Schinzel.theoremA_plane_iff_primitive_reciprocal
#print axioms Schinzel.exists_trace_associate
#print axioms Schinzel.trace_test
#print axioms Schinzel.theoremA_plane_iff_trace

open Lean in
run_cmd do
  let env ← getEnv
  let entries := env.header.moduleData
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut total : Nat := 0
  let mut modules : Nat := 0
  for modName in env.header.moduleNames, decls in entries do
    if (`Schinzel).isPrefixOf modName then
      modules := modules + 1
      for name in decls.constNames do
        let deps ← collectAxioms name
        total := total + 1
        for dep in deps do
          unless allowed.contains dep do
            throwError "{name} depends on forbidden axiom {dep}"
  if total == 0 then throwError "No project declarations found"
  logInfo m!"Axiom audit passed for {total} exported declarations in {modules} modules."
