import Target
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff

namespace TriRamsey

open scoped Classical
open Finset
variable {N : ℕ} {o : Fin N → Fin N → Prop} {x y z : Fin N}

noncomputable def outN (o : Fin N → Fin N → Prop) (x : Fin N) :=
  univ.filter (o x)

noncomputable def inN (o : Fin N → Fin N → Prop) (x : Fin N) :=
  univ.filter fun y => o y x

noncomputable def deg (o : Fin N → Fin N → Prop) (x : Fin N) :=
  (outN o x).card

noncomputable def pool (o : Fin N → Fin N → Prop) (x y : Fin N) :=
  outN o x ∩ inN o y

@[simp] theorem mem_outN : z ∈ outN o x ↔ o x z := by simp [outN]
@[simp] theorem mem_inN : z ∈ inN o x ↔ o z x := by simp [inN]
@[simp] theorem mem_pool : z ∈ pool o x y ↔ o x z ∧ o z y := by simp [pool]

theorem no_reverse (t : ramseyIsTournament o) (xy : o x y) : ¬ o y x := by
  have ne : x ≠ y := by rintro rfl; exact t.1 x xy
  exact (t.2 x y ne).mp xy

theorem degree_id (t : ramseyIsTournament o) (xy : o x y) :
    deg o x + (pool o y x).card = deg o y + (pool o x y).card + 1 := by
  have left : outN o x \ outN o y = insert y (pool o x y) := by
    ext v
    simp only [mem_sdiff,mem_insert,mem_outN,mem_pool]
    by_cases eq : v = y
    · subst v
      simp [xy,t.1]
    · rw [t.2 v y eq]
      simp [eq]
  have right : outN o y \ outN o x = pool o y x := by
    ext v
    simp only [mem_sdiff,mem_outN,mem_pool]
    by_cases eq : v = x
    · subst v
      simp [no_reverse t xy]
    · rw [t.2 v x eq]
  have h := card_sdiff_add_card_inter (outN o x) (outN o y)
  have g := card_sdiff_add_card_inter (outN o y) (outN o x)
  have miss : y ∉ pool o x y := by simp [t.1]
  rw [left,card_insert_of_notMem miss] at h
  rw [right,inter_comm] at g
  unfold deg
  omega

end TriRamsey
