import Pools
import DegreeCount
import Mathlib.Data.Finset.Max

namespace TriRamsey

open Finset
open scoped Classical

variable {N : ℕ} {o : Fin N → Fin N → Prop}

private theorem complement_deg (t : ramseyIsTournament o) (x : Fin N) :
    deg o x + deg (fun a b => o b a) x + 1 = N := by
  simpa only [deg, outN, card_univ, Fintype.card_fin] using internal_total t univ x (mem_univ _)

private theorem pool_reverse (o : Fin N → Fin N → Prop) (x y : Fin N) :
    pool (fun a b => o b a) x y = pool o y x := by
  ext z
  simp [and_comm]

private theorem from_outN {S : Finset (Fin N)} {x : Fin N} (sub : S ⊆ outN o x)
    (y : Fin N) : (S.filter (fun u => o u y)).card ≤ (pool o x y).card := by
  apply card_le_card
  intro u hu
  obtain ⟨mem, uy⟩ := mem_filter.mp hu
  exact mem_pool.mpr ⟨mem_outN.mp (sub mem), uy⟩

/-- Pick the two extreme degrees, then a high-indegree vertex in the
out-neighborhood of the maximum. -/
theorem high_pair (t : ramseyIsTournament o) (M : ℕ) (size : N = 4*(M+3)) :
    ∃ x z w, x ≠ z ∧ x ≠ w ∧ (∀ i, deg o i ≤ deg o x) ∧
      (∀ i, deg o z ≤ deg o i) ∧ M+3 ≤ (pool o x w).card := by
  have ne : (univ : Finset (Fin N)).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
  obtain ⟨x, _, maxX⟩ := exists_max_image univ (deg o) ne
  obtain ⟨z, _, minZ⟩ := exists_min_image univ (deg o) ne
  have hi (i) := maxX i (mem_univ _)
  have lo (i) := minZ i (mem_univ _)
  have cap := internal_bound t univ (deg o x) (fun i _ => hi i)
  rw [card_univ, Fintype.card_fin] at cap
  have xz : x ≠ z := by
    intro eq
    subst z
    let rev := fun a b => o b a
    have best (i) : deg rev i ≤ deg rev x := by
      have := complement_deg t x
      have := complement_deg t i
      have low := lo i
      unfold rev
      omega
    have revcap := internal_bound (reverse_tournament t) univ (deg rev x) (fun i _ => best i)
    rw [card_univ, Fintype.card_fin] at revcap
    have sum : deg o x + deg rev x + 1 = N := complement_deg t x
    omega
  have good : ∃ w ∈ outN o x, M+3 ≤ (pool o x w).card := by
    by_contra! bad
    have small : deg o x ≤ 2*(M+2)+1 :=
      internal_bound (reverse_tournament t) (outN o x) (M+2) fun i hi =>
        (from_outN (o := o) (x := x) (Finset.Subset.refl _) i).trans
          (Nat.le_of_lt_succ (bad i hi))
    omega
  obtain ⟨w, hw, large⟩ := good
  exact ⟨x,z,w,xz,fun eq => t.1 _ (eq ▸ mem_outN.mp hw),hi,lo,large⟩

private noncomputable def excluded (o : Fin N → Fin N → Prop) (x : Fin N) (k : ℕ) :=
  univ.filter fun y => y ≠ x ∧ (pool o x y).card ≤ k

/-- Split bad endpoints according to their orientation relative to x.
The degree deficit contributes only on the incoming side. -/
private theorem excluded_card (t : ramseyIsTournament o) (x : Fin N) (k loss : ℕ)
    (top : ∀ y, deg o y ≤ deg o x + loss) :
    (excluded o x k).card ≤ 4*k + 2 + 2*loss := by
  let A := (excluded o x k).filter (o x)
  let B := (excluded o x k).filter fun y => o y x
  have left : A.card ≤ 2*k+1 := by
    have sub : A ⊆ outN o x := fun _ hu => mem_outN.mpr (mem_filter.mp hu).2
    apply internal_bound (reverse_tournament t)
    intro i hi
    exact (from_outN sub i).trans (mem_filter.mp (mem_filter.mp hi).1).2.2
  have right : B.card ≤ 2*(k+loss)+1 := by
    apply internal_bound t
    intro i hi
    obtain ⟨mem, ix⟩ := mem_filter.mp hi
    have le := (mem_filter.mp mem).2.2
    have id := degree_id t ix
    have cap := top i
    have small : (pool o i x).card ≤ k+loss := by omega
    refine le_trans (card_le_card ?_) small
    intro u hu
    obtain ⟨inside, iu⟩ := mem_filter.mp hu
    exact mem_pool.mpr ⟨iu, (mem_filter.mp inside).2⟩
  have cover : excluded o x k ⊆ A ∪ B := by
    intro i hi
    by_cases h : o x i
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,(t.2 i x (mem_filter.mp hi).2.1).mpr h⟩)
  have add := (card_le_card cover).trans (card_union_le A B)
  omega

theorem middle (t : ramseyIsTournament o) {x z v : Fin N}
    (hi : ∀ i, deg o i ≤ deg o x) (lo : ∀ i, deg o z ≤ deg o i) (a b : ℕ)
    (room : 4*a+4*b+6+2*(deg o v - deg o z) < N) :
    ∃ y, y ≠ x ∧ y ≠ v ∧ a+1 ≤ (pool o x y).card ∧ b+1 ≤ (pool o y v).card := by
  let rev := fun i j => o j i
  let A := excluded o x a
  let B := excluded rev v b
  have left : A.card ≤ 4*a+2+2*0 := excluded_card t x a 0 hi
  have loss (i) : deg rev i ≤ deg rev v + (deg o v - deg o z) := by
    have i' : deg o i + deg rev i + 1 = N := complement_deg t i
    have v' : deg o v + deg rev v + 1 = N := complement_deg t v
    have low := lo i
    omega
  have right := excluded_card (reverse_tournament t) v b (deg o v - deg o z) loss
  have small : (insert x (insert v (A ∪ B))).card < (univ : Finset (Fin N)).card := by
    change B.card ≤ _ at right
    rw [card_univ,Fintype.card_fin]
    have u := card_union_le A B
    have xv := card_insert_le x (insert v (A ∪ B))
    have vv := card_insert_le v (A ∪ B)
    omega
  obtain ⟨y, _, miss⟩ := exists_mem_notMem_of_card_lt_card small
  simp only [mem_insert,mem_union,not_or] at miss
  obtain ⟨yx,yv,na,nb⟩ := miss
  refine ⟨y,yx,yv,?_,?_⟩
  · exact Nat.lt_of_not_ge fun h => na (mem_filter.mpr ⟨mem_univ _,yx,h⟩)
  · apply Nat.lt_of_not_ge
    intro h
    apply nb
    exact mem_filter.mpr ⟨mem_univ _,yv,by rwa [pool_reverse]⟩

end TriRamsey
