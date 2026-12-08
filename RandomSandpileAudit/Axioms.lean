module

public import RandomSandpile.Assembly.Main
public import RandomSandpile.Assembly.FeyLevinePeresTerminal
public import RandomSandpile.Assembly.OpenOdometer
public import RandomSandpile.Proofs.Sec7.PegdenSmartTouchingTrace
public import RandomSandpile.Proofs.PegdenSmartProp25
public import RandomSandpile.Proofs.IshiiLaplacian

@[expose] public section

/-! The axiom report of every numbered result of the paper and selected cited results;
`scripts/check_axioms.py` checks it.

Each numbered result is reported through its theorems in `RandomSandpile/Assembly/Main.lean`: Theorem
1.1, Lemma 6.2 and Theorem 9.2 have three, two and five theorems. The `_final` theorems apply
proved formalized literature inputs internally; compatibility reductions retain their arguments.
The named-odometer statements of Propositions 3.1 and 3.2 are in
`RandomSandpile/Assembly/OpenOdometer.lean`. -/

-- Theorem 1.1
#print axioms RandomSandpile.mainTheoremLawRadius_final               -- Theorem 1.1, weaker form
#print axioms RandomSandpile.mainTheorem_final                        -- Theorem 1.1
#print axioms RandomSandpile.mainTheoremPrinted_final                 -- Theorem 1.1, printed radius

-- Section 3
#print axioms RandomSandpile.leastAction_final                        -- Proposition 3.1
#print axioms RandomSandpile.abelianDecomposition_final               -- Proposition 3.2
#print axioms RandomSandpile.least_action_openOdometer                 -- Proposition 3.1, named odometer
#print axioms RandomSandpile.abelian_decomposition_openOdometer        -- Proposition 3.2, named odometer
#print axioms RandomSandpile.burning_final                            -- Proposition 3.3
#print axioms RandomSandpile.recurrentOfToppled_final                 -- Proposition 3.4

-- Section 5
#print axioms RandomSandpile.stabilizingLegal_final                   -- Lemma 5.1
#print axioms RandomSandpile.abp_final                                -- Lemma 5.2
#print axioms RandomSandpile.concaveEnvelopeRep_final                 -- Proposition 5.1
#print axioms RandomSandpile.mongeAmpereRep_final                     -- Lemma 5.3
#print axioms RandomSandpile.muBounded_final                          -- Lemma 5.4
#print axioms RandomSandpile.harnackQuadratic_final                   -- Proposition 5.2
#print axioms RandomSandpile.subadditiveErgodic_final                 -- Proposition 5.3
#print axioms RandomSandpile.muConvergence_final                      -- Lemma 5.5

-- Section 6
#print axioms RandomSandpile.muMonotone_final                         -- Lemma 6.1
#print axioms RandomSandpile.strictConcavityBeta_final                -- Lemma 6.2
#print axioms RandomSandpile.strictConcavity_final                    -- Lemma 6.2
#print axioms RandomSandpile.muLipschitz_final                        -- Lemma 6.3
#print axioms RandomSandpile.effectiveOperatorBasic_final             -- Lemma 6.4

-- Section 7
#print axioms RandomSandpile.oneDimToppling_final                     -- Lemma 7.1
#print axioms RandomSandpile.compactness_final                        -- Lemma 7.2
#print axioms RandomSandpile.divisibleHomogenize_final                -- Lemma 7.3
#print axioms RandomSandpile.odometerLowerBound_final                 -- Lemma 7.4
#print axioms RandomSandpile.flat_final                               -- Lemma 7.5
#print axioms RandomSandpile.pegdenSmartRegularity_final              -- Lemma 7.6

-- Section 8
#print axioms RandomSandpile.divisibleLeastAction_final               -- Proposition 8.1
#print axioms RandomSandpile.divisibleHomogenizeDomain_final          -- Lemma 8.1
#print axioms RandomSandpile.divisibleTheorem_final                   -- Theorem 8.2

-- Section 9
#print axioms RandomSandpile.openBoundaryTheorem_final                -- Theorem 9.1
#print axioms RandomSandpile.singleSourceTheoremRecurrent_final       -- Theorem 9.2, height-bound form
#print axioms RandomSandpile.singleSourceTheoremRecurrentVT_final     -- Theorem 9.2, vanishing tail
#print axioms RandomSandpile.recurrentOperatorIdentification_final    -- Theorem 9.2, identification
#print axioms RandomSandpile.recurrentOperatorZeroBackgroundDifference_final  -- Theorem 9.2, zero background
#print axioms RandomSandpile.recurrentOperatorProperties_final         -- Theorem 9.2, the recurrent operator
#print axioms RandomSandpile.singleSourceTheoremD2_final                -- original operator, d = 2

-- Cited results: Pegden–Smart, Propositions 2.4 and 2.5
#print axioms RandomSandpile.peano_matrix_trace_ae
#print axioms RandomSandpile.pegden_smart_prop25_boundary_relative

#print axioms RandomSandpile.feyLevinePeres_radius_of_stabilization

-- Ishii, Theorem 1 for the Laplacian
#print axioms RandomSandpile.neg_integral_mul_le_integral_mul_laplacian_of_local_bound
#print axioms RandomSandpile.neg_integral_mul_le_integral_mul_laplacian
