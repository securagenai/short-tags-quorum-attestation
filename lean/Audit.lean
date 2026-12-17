import ShortAttest

/-! Axioms behind every theorem of the development, file by file.  Expected: only Lean's
    standard `propext`, `Classical.choice` and `Quot.sound`, or a subset.  No `sorryAx`,
    and no `Lean.ofReduceBool` (that is, no `native_decide`). -/

-- Basic.lean (9)
#print axioms ShortAttest.sumFin_eq_zero
#print axioms ShortAttest.sumFin_le_sumFin
#print axioms ShortAttest.sumFin_add
#print axioms ShortAttest.sumFin_le_mul
#print axioms ShortAttest.sumFin_const
#print axioms ShortAttest.sumFin_le_sparse
#print axioms ShortAttest.sumFin_listSum
#print axioms ShortAttest.listSum_le_mul
#print axioms ShortAttest.listSum_le_listSum

-- Counting.lean (2)
#print axioms ShortAttest.length_le_countP3
#print axioms ShortAttest.discrepancy_count

-- Game.lean (4)
#print axioms ShortAttest.Good.tail
#print axioms ShortAttest.cnt1_zero
#print axioms ShortAttest.cnt1_le
#print axioms ShortAttest.bnd_eq

-- Union.lean (8)
#print axioms ShortAttest.choose_zero_right
#print axioms ShortAttest.masks_length
#print axioms ShortAttest.mem_masks
#print axioms ShortAttest.masks_complete
#print axioms ShortAttest.ind_exists_le
#print axioms ShortAttest.cntU_le_sum
#print axioms ShortAttest.adaptive_soundness
#print axioms ShortAttest.adaptive_soundness_prob

-- Compute.lean (3)
#print axioms ShortAttest.misB_iff
#print axioms ShortAttest.goodB_iff
#print axioms ShortAttest.cntU_eq_cntUB

-- Poly.lean (13)
#print axioms ShortAttest.divX_length
#print axioms ShortAttest.divX_eval
#print axioms ShortAttest.divX_zero
#print axioms ShortAttest.roots_zero
#print axioms ShortAttest.eval_sub
#print axioms ShortAttest.eq_of_sub_zero
#print axioms ShortAttest.agree_points
#print axioms ShortAttest.listFin_length
#print axioms ShortAttest.listFin_mem
#print axioms ShortAttest.listFin_nodup
#print axioms ShortAttest.rs_agree
#print axioms ShortAttest.rs_freeze
#print axioms ShortAttest.rs_adaptive_soundness

-- Unique.lean (7)
#print axioms ShortAttest.countP_inter
#print axioms ShortAttest.countP_split
#print axioms ShortAttest.honest_intersection
#print axioms ShortAttest.unique_claim
#print axioms ShortAttest.rs_unique_claim
#print axioms ShortAttest.exampleA_unique_condition
#print axioms ShortAttest.exampleB_unique_condition_fails

-- Numeric.lean (17)
#print axioms ShortAttest.nth_append_zero
#print axioms ShortAttest.nth_zipWith_add
#print axioms ShortAttest.row_nth
#print axioms ShortAttest.choose_125_32
#print axioms ShortAttest.choose_94_17
#print axioms ShortAttest.exampleA_numeric
#print axioms ShortAttest.exampleB_numeric
#print axioms ShortAttest.exampleA_numeric_tenths
#print axioms ShortAttest.exampleB_numeric_tenths
#print axioms ShortAttest.clear_division
#print axioms ShortAttest.clear_division_pow
#print axioms ShortAttest.exampleA
#print axioms ShortAttest.exampleB
#print axioms ShortAttest.exampleA_rs
#print axioms ShortAttest.exampleB_rs
#print axioms ShortAttest.exampleA_rs_tenths
#print axioms ShortAttest.exampleB_rs_tenths

-- Sanity.lean (16)
#print axioms ShortAttest.Sanity.agree7
#print axioms ShortAttest.Sanity.two_points
#print axioms ShortAttest.Sanity.freeze7
#print axioms ShortAttest.Sanity.attack_valid
#print axioms ShortAttest.Sanity.attack_count_exec
#print axioms ShortAttest.Sanity.attack_count
#print axioms ShortAttest.Sanity.bound_value
#print axioms ShortAttest.Sanity.tight
#print axioms ShortAttest.Sanity.below_total
#print axioms ShortAttest.Sanity.nzd7
#print axioms ShortAttest.Sanity.enc7_inj
#print axioms ShortAttest.Sanity.pt7_inj
#print axioms ShortAttest.Sanity.code_eq
#print axioms ShortAttest.Sanity.rs_instance
#print axioms ShortAttest.Sanity.rs_instance_tight
#print axioms ShortAttest.Sanity.unique_instance
