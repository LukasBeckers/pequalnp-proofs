import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_gct_137_aux

def poly (x : ℝ) : ℝ :=
  200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6

theorem poly_cont : Continuous poly := by
  unfold poly
  fun_prop

theorem root_pos_neg {a b : ℝ} (hab : a ≤ b) (ha : 0 < poly a) (hb : poly b < 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ poly x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (poly b) (poly a) := ⟨le_of_lt hb, le_of_lt ha⟩
  obtain ⟨x, hxIcc, hpx⟩ :=
    intermediate_value_Icc' hab poly_cont.continuousOn hmem
  refine ⟨x, ?_, ?_, hpx⟩
  · exact lt_of_le_of_ne hxIcc.1 (fun h => by rw [← h] at hpx; linarith)
  · exact lt_of_le_of_ne hxIcc.2 (fun h => by rw [h] at hpx; linarith)

theorem root_neg_pos {a b : ℝ} (hab : a ≤ b) (ha : poly a < 0) (hb : 0 < poly b) :
    ∃ x : ℝ, a < x ∧ x < b ∧ poly x = 0 := by
  have hmem : (0 : ℝ) ∈ Set.Icc (poly a) (poly b) := ⟨le_of_lt ha, le_of_lt hb⟩
  obtain ⟨x, hxIcc, hpx⟩ :=
    intermediate_value_Icc hab poly_cont.continuousOn hmem
  refine ⟨x, ?_, ?_, hpx⟩
  · exact lt_of_le_of_ne hxIcc.1 (fun h => by rw [← h] at hpx; linarith)
  · exact lt_of_le_of_ne hxIcc.2 (fun h => by rw [h] at hpx; linarith)

theorem p0 : 0 < poly 0 := by
  unfold poly
  norm_num

theorem p12 : poly (1 / 2) < 0 := by
  unfold poly
  norm_num

theorem p710 : 0 < poly (7 / 10) := by
  unfold poly
  norm_num

theorem p910 : poly (9 / 10) < 0 := by
  unfold poly
  norm_num

theorem p1 : 0 < poly 1 := by
  unfold poly
  norm_num

theorem main_proof :
    ∃ S : Finset ℝ, 4 ≤ S.card ∧
      ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 := by
  obtain ⟨r1, hr1a, hr1b, hr1p⟩ := root_pos_neg (by norm_num) p0 p12
  obtain ⟨r2, hr2a, hr2b, hr2p⟩ := root_neg_pos (by norm_num) p12 p710
  obtain ⟨r3, hr3a, hr3b, hr3p⟩ := root_pos_neg (by norm_num) p710 p910
  obtain ⟨r4, hr4a, hr4b, hr4p⟩ := root_neg_pos (by norm_num) p910 p1
  have h12 : r1 ≠ r2 := ne_of_lt (lt_trans hr1b hr2a)
  have h13 : r1 ≠ r3 := ne_of_lt (lt_trans hr1b (lt_trans (by norm_num : (1 / 2 : ℝ) < 7 / 10) hr3a))
  have h14 : r1 ≠ r4 := ne_of_lt (lt_trans hr1b (lt_trans (by norm_num : (1 / 2 : ℝ) < 9 / 10) hr4a))
  have h23 : r2 ≠ r3 := ne_of_lt (lt_trans hr2b hr3a)
  have h24 : r2 ≠ r4 := ne_of_lt (lt_trans hr2b (lt_trans (by norm_num : (7 / 10 : ℝ) < 9 / 10) hr4a))
  have h34 : r3 ≠ r4 := ne_of_lt (lt_trans hr3b hr4a)
  refine ⟨{r1, r2, r3, r4}, ?_, ?_⟩
  · simp [h12, h13, h14, h23, h24, h34]
  · intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨hr1a, lt_trans hr1b (by norm_num), hr1p⟩
    · exact ⟨lt_trans (by norm_num) hr2a, lt_trans hr2b (by norm_num), hr2p⟩
    · exact ⟨lt_trans (by norm_num) hr3a, lt_trans hr3b (by norm_num), hr3p⟩
    · exact ⟨lt_trans (by norm_num) hr4a, hr4b, hr4p⟩

end PEqualNP.Outside.L_gct_137_aux

theorem PEqualNP.Outside.L_gct_137 :
    ∃ S : Finset ℝ, 4 ≤ S.card ∧ ∀ x ∈ S, 0 < x ∧ x < 1 ∧ 200 * x ^ 14 - 200 * x ^ 13 + 25 * x ^ 2 - 25 * x + 6 = 0 :=
  PEqualNP.Outside.L_gct_137_aux.main_proof
