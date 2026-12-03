import PEqualNP.Defs
import PEqualNP.Library.Helpers.MarkedInversionRank
import PEqualNP.MetaComplexity.Helpers.PermInputs

namespace PEqualNP.Outside.L_meta_131231_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket
open PEqualNP.MetaComplexity.Helpers.PermInputs PEqualNP.MarkedInversionRank

private def embed : Fin 6 → Fin 8 := fun i => ⟨i.val, by omega⟩

private lemma rel_append (x : Fin 6 → Bool) :
    Rel 6 8 embed (List.ofFn x) (List.ofFn x ++ [false, true]) := by
  refine ⟨by simp, by simp, ?_⟩
  intro w
  unfold wmap
  split
  · rename_i hw
    have hw' : (embed ⟨w, hw⟩ : ℕ) = w := rfl
    rw [hw', List.getD_append _ _ _ _ (by simpa using hw)]
  · rename_i hw
    rw [List.getD_eq_default _ _ (by simp), List.getD_eq_default _ _ (by simp [Nat.le_of_not_lt hw])]

private lemma relabel_fan (C : Circuit) (hfan : FanInTwo C) :
    FanInTwo (relabel 6 8 embed C) := by
  intro g hg
  obtain ⟨g0, hg0, rfl⟩ := List.mem_map.1 hg
  exact ⟨(hfan g0 hg0).1, by simpa [relGate] using (hfan g0 hg0).2⟩

private lemma filter_map_length {α : Type*} (f : α → α) (p : α → Bool)
    (hp : ∀ x, p (f x) = p x) (l : List α) :
    ((l.map f).filter p).length = (l.filter p).length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons, hp]
    cases p x <;> simp [ih]

private lemma relabel_notCount (C : Circuit) :
    notCount (relabel 6 8 embed C) = notCount C := by
  unfold notCount relabel
  exact filter_map_length (relGate 6 8 embed) _ (fun _ => rfl) C.gates

private lemma relabel_eval (C : Circuit) (x : Fin 6 → Bool) :
    ((relabel 6 8 embed C).wires (List.ofFn x ++ [false, true])).getD
      (relabel 6 8 embed C).output false = C.eval (List.ofFn x) := by
  exact (rel_fold 6 8 embed C.gates _ _ (rel_append x)).2.2 C.output

private def vec (m : Nat) : Fin 6 → Bool := fun i => m.testBit i.val

private lemma vec_le_01 : vec 18 ≤ vec 19 := by decide
private lemma vec_le_12 : vec 19 ≤ vec 31 := by decide
private lemma vec_le_23 : vec 31 ≤ vec 63 := by decide

private lemma tab_18 :
    (24205383160950944 : Nat).testBit (tableIndex (vec 18)) = true := by decide
private lemma tab_19 :
    (24205383160950944 : Nat).testBit (tableIndex (vec 19)) = false := by decide
private lemma tab_31 :
    (24205383160950944 : Nat).testBit (tableIndex (vec 31)) = true := by decide
private lemma tab_63 :
    (24205383160950944 : Nat).testBit (tableIndex (vec 63)) = false := by decide

theorem main :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (24205383160950944 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C := by
  intro C hfan hev
  let C' := relabel 6 8 embed C
  have hfan' : FanInTwo C' := relabel_fan C hfan
  obtain ⟨h, hmono, hbound, hstep⟩ := circuit_rank (n := 6) C' hfan'
  have h01_le : h (vec 18) ≤ h (vec 19) := hmono vec_le_01
  have h12_le : h (vec 19) ≤ h (vec 31) := hmono vec_le_12
  have h23_le : h (vec 31) ≤ h (vec 63) := hmono vec_le_23
  have h01_ne : h (vec 18) ≠ h (vec 19) := by
    intro heq
    have h18 : (C'.wires (List.ofFn (vec 18) ++ [false, true])).getD C'.output false = true := by
      rw [relabel_eval, hev, tab_18]
    have h19 : (C'.wires (List.ofFn (vec 19) ++ [false, true])).getD C'.output false = false := by
      rw [relabel_eval, hev, tab_19]
    have hcontra := hstep (vec 18) (vec 19) vec_le_01 heq C'.output h18
    rw [h19] at hcontra
    exact Bool.noConfusion hcontra
  have h23_ne : h (vec 31) ≠ h (vec 63) := by
    intro heq
    have h31 : (C'.wires (List.ofFn (vec 31) ++ [false, true])).getD C'.output false = true := by
      rw [relabel_eval, hev, tab_31]
    have h63 : (C'.wires (List.ofFn (vec 63) ++ [false, true])).getD C'.output false = false := by
      rw [relabel_eval, hev, tab_63]
    have hcontra := hstep (vec 31) (vec 63) vec_le_23 heq C'.output h31
    rw [h63] at hcontra
    exact Bool.noConfusion hcontra
  have hlt : 2 < 2 ^ notCount C := by
    have hb := hbound (vec 63)
    rw [relabel_notCount] at hb
    omega
  by_contra hlt2
  have hle1 : notCount C ≤ 1 := by omega
  have hpow : 2 ^ notCount C ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) hle1
  omega

end PEqualNP.Outside.L_meta_131231_aux

theorem PEqualNP.Outside.L_meta_131231 :
    ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C →
      (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
        (24205383160950944 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
      2 ≤ PEqualNP.NotBracket.notCount C :=
  PEqualNP.Outside.L_meta_131231_aux.main
