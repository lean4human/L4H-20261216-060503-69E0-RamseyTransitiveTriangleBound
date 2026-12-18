import Target
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card

namespace TriRamsey

open Finset
open scoped Classical

variable {N : ℕ} {o : Fin N → Fin N → Prop}

theorem reverse_tournament (t : ramseyIsTournament o) :
    ramseyIsTournament (fun x y => o y x) :=
  ⟨t.1, fun a b ne => t.2 b a ne.symm⟩

theorem internal_total (t : ramseyIsTournament o) (S : Finset (Fin N)) (x : Fin N)
    (hx : x ∈ S) :
    (S.filter (o x)).card + (S.filter (fun y => o y x)).card + 1 = S.card := by
  have dis : Disjoint (S.filter (o x)) (S.filter fun y => o y x) := by
    apply disjoint_left.mpr
    intro y hy hy'
    have e := (mem_filter.mp hy).2
    have ne : x ≠ y := by rintro rfl; exact t.1 _ e
    exact (t.2 x y ne).mp e (mem_filter.mp hy').2
  have eq : S.filter (o x) ∪ S.filter (fun y => o y x) = S.erase x := by
    ext y
    by_cases h : y = x
    · simp [h, t.1]
    · simp only [mem_union, mem_filter, mem_erase, t.2 y x h]
      tauto
  rw [← card_union_of_disjoint dis, eq, card_erase_add_one hx]

/-- In a tournament on s vertices with all outdegrees at most k,
counting internal edges gives s(s-1) ≤ 2ks. -/
theorem internal_bound (t : ramseyIsTournament o) (S : Finset (Fin N)) (k : ℕ)
    (le : ∀ x ∈ S, (S.filter (o x)).card ≤ k) : S.card ≤ 2*k+1 := by
  have count (p : Fin N → Prop) [DecidablePred p] :
      (S.filter p).card = ∑ i ∈ S, (if p i then 1 else 0 : ℕ) := by simp
  have rev : (∑ x ∈ S, (S.filter (o x)).card) =
      ∑ x ∈ S, (S.filter fun y => o y x).card := by
    simp_rw [count]
    exact sum_comm
  have all := sum_congr (s₁ := S) (s₂ := S) rfl (fun x hx => internal_total t S x hx)
  have cap := sum_le_sum (s := S) le
  rw [sum_add_distrib, sum_add_distrib, ← rev] at all
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at all cap
  by_contra! gt
  have big := Nat.mul_lt_mul_of_pos_left gt (show 0 < S.card by omega)
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm] at big
  omega

end TriRamsey
