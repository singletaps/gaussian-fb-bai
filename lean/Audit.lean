import GaussianBAI

/-!
# Comprehensive Named Axiom & Theorem Audit for `GaussianBAI`

Run with `lake env lean -DwarningAsError=true Audit.lean`.
Every `#print axioms` output MUST depend ONLY on Lean's three standard axioms:
`[propext, Classical.choice, Quot.sound]`
(ZERO `sorryAx`, ZERO custom axioms, ZERO `Lean.ofReduceBool` / `native_decide`).
For an exhaustive scan of every declaration across all imported `GaussianBAI.*`
modules, see `LibraryAudit.lean`.
-/

-- Base BAI Foundation (K ≥ 5, K = 3,4 Obstructions, Reference-Value Exact Rate)
#print axioms GaussianBAI.Base.variance_lower
#print axioms GaussianBAI.Base.no_fixed_cutoff_three
#print axioms GaussianBAI.Base.no_fixed_cutoff_four
#print axioms GaussianBAI.Base.variance_with_reference

-- Theorem 1: K = 3 Rational Pathwise Converse (E*(3) ≤ 7/64 < 1/9)
#print axioms GaussianBAI.Theorem1.unitGap
#print axioms GaussianBAI.Theorem1.pathwise_converse
#print axioms GaussianBAI.Theorem1.rate_lt_benchmark3

-- Theorem 2: K = 3 Algebraic Pathwise Converse (E*(3) ≤ B_sharp < 7/64)
#print axioms GaussianBAI.Theorem2.unitGap
#print axioms GaussianBAI.Theorem2.pathwise_converse
#print axioms GaussianBAI.Theorem2.BSharp_lt_7_64
#print axioms GaussianBAI.Theorem2.BSharp_lt_benchmark3

-- Theorem 3: K = 3 Static Lower Bound & Attainment (a = 5/12 yields 125/1152)
#print axioms GaussianBAI.theorem3_k3_lower_bound
#print axioms GaussianBAI.theorem3_attainment

-- Proposition 1: K = 4 Global Convexity Obstruction
#print axioms GaussianBAI.Prop1.proposition1_convex_obstruction

-- Lemma 1 & Theorem 4: Asymmetric Doubly-Centered Bound & K = 4 Static Bound (2107/22500)
#print axioms GaussianBAI.asymmetric_doubly_centered_bound
#print axioms GaussianBAI.Theorem4.theorem4_k4_static_bound

-- Theorem 6: K = 3 Adaptive Strict Separation (E*(3) > 125/1152)
#print axioms GaussianBAI.Theorem6.stage0_zero_loss
#print axioms GaussianBAI.Theorem6.lemma2_two_cutoff_matrix
#print axioms GaussianBAI.Theorem6.pruned_ball_perturbation
#print axioms GaussianBAI.Theorem6.theorem6_final_exponent

-- Theorem 7: K = 3 Sharp Dynamic 3-Prior Causal Converse (E*(3) ≤ 543/5000 < B_sharp)
#print axioms GaussianBAI.Theorem7.shift_menu_size
#print axioms GaussianBAI.Theorem7.boundary_exhaustiveness
#print axioms GaussianBAI.Theorem7.checkConvTree_sound
#print axioms GaussianBAI.Theorem7.middle_wedge_converse
#print axioms GaussianBAI.Theorem7.theorem7_causal_boundary
#print axioms GaussianBAI.Theorem7.theorem7_sharp_converse_boundary
#print axioms GaussianBAI.Theorem7.rate_lt_BSharp

-- Theorem 8: K = 3 Barrier A — Finite-N Minimax Bellman Recursion (D_HJI(f_3) = 125/1152)
#print axioms GaussianBAI.Theorem8.exact_moat_lemma
#print axioms GaussianBAI.Theorem8.theorem8_finite_N_tuning
#print axioms GaussianBAI.Theorem8.near_maximizer_locks_moat
#print axioms GaussianBAI.Theorem8.theorem8_bellman_upper
#print axioms GaussianBAI.Theorem8.theorem8_bellman_lower
#print axioms GaussianBAI.Theorem8.theorem8_exact_limit

-- Theorem 9: K = 3 3-Instance Floor & Four-Tier Separation Chain (≥ 5431/50000 > 543/5000)
#print axioms GaussianBAI.Theorem9.theorem9A_attainment
#print axioms GaussianBAI.Theorem9.checkB1Tree_sound
#print axioms GaussianBAI.Theorem9.checkATree_sound
#print axioms GaussianBAI.Theorem9.theorem9B_universal_3inst_floor
#print axioms GaussianBAI.Theorem9.four_tier_separation_chain

-- Theorem 5 (K = 4 Exact Resolution: E*(4) = 3/32):
-- Parts 1-3 (DualCore & Tails), Parts 4-5 (Origin & 12 Corner Balls),
-- and Parts 6-7 Kernel Soundness (IntDualSound & ReplaySound)
#print axioms GaussianBAI.K4.primal_dual_sound
#print axioms GaussianBAI.K4.primal_dual_persp3_sound
#print axioms GaussianBAI.K4.box3_quad_lower
#print axioms GaussianBAI.K4.coupled_3regime_tiling
#print axioms GaussianBAI.K4.checkB2PerspVertInt_sound
#print axioms GaussianBAI.K4.tailA_bound
#print axioms GaussianBAI.K4.tailB1_bound
#print axioms GaussianBAI.K4.tailB2_bound
#print axioms GaussianBAI.K4.center_ball_dual_reduction
#print axioms GaussianBAI.K4.center_ball_inner_A
#print axioms GaussianBAI.K4.center_ball_inner_B
#print axioms GaussianBAI.K4.checkDC4Tree_sound
#print axioms GaussianBAI.K4.cert_sparse_nonneg
#print axioms GaussianBAI.K4.part4_giant_origin_center_ball
#print axioms GaussianBAI.K4.checkTagged5_sound
#print axioms GaussianBAI.K4.rank1_corner_dual_sound
#print axioms GaussianBAI.K4.part5_all_12_corner_balls
#print axioms GaussianBAI.K4.checkGridCoverBool_sound
#print axioms GaussianBAI.K4.unpackDual4Int_sound
#print axioms GaussianBAI.K4.evalDual4NumInt_sound
#print axioms GaussianBAI.K4.hessianDiagNumInt_sound
#print axioms GaussianBAI.K4.dualLB4_ge_of_inConv
#print axioms GaussianBAI.K4.verifySliceDual_sound
#print axioms GaussianBAI.K4.checkSliceCenter_sound
#print axioms GaussianBAI.K4.checkSliceCorner_sound
#print axioms GaussianBAI.K4.checkSliceTree_sound
#print axioms GaussianBAI.K4.verifyInteriorDual_sound
#print axioms GaussianBAI.K4.checkInteriorEmpty_sound
#print axioms GaussianBAI.K4.checkInteriorCenter_sound
#print axioms GaussianBAI.K4.checkInteriorBlockCenter_sound
#print axioms GaussianBAI.K4.checkInteriorPiece_sound
#print axioms GaussianBAI.K4.checkInteriorBlock_sound
