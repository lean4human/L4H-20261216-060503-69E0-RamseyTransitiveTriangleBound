import Degrees

namespace TriRamsey
open Finset
open scoped Classical

variable {N : ℕ} {o : Fin N → Fin N → Prop} {x y z : Fin N} {a b c : ℕ}

def Selected (o : Fin N → Fin N → Prop) (x y z : Fin N) (a b c : ℕ) : Prop :=
  ∃ A B C : Finset (Fin N), A ⊆ pool o x y ∧ B ⊆ pool o y z ∧ C ⊆ pool o x z ∧
    A.card = a ∧ B.card = b ∧ C.card = c ∧
    Disjoint A B ∧ Disjoint A C ∧ Disjoint B C ∧
    ∀ u ∈ A ∪ B ∪ C, u ≠ x ∧ u ≠ y ∧ u ≠ z

private theorem choose_free (P E : Finset (Fin N)) (v : Fin N) (r : ℕ)
    (room : r + E.card + 1 ≤ P.card) :
    ∃ A ⊆ P, A.card = r ∧ Disjoint A E ∧ v ∉ A := by
  have large : r ≤ (P \ insert v E).card := by
    have h := card_le_card_sdiff_add_card (s := P) (t := insert v E)
    have k := card_insert_le v E
    omega
  obtain ⟨A,sub,card⟩ := exists_subset_card_eq large
  exact ⟨A,fun _ h => (mem_sdiff.mp (sub h)).1,card,
    disjoint_left.mpr fun _ h k => (mem_sdiff.mp (sub h)).2 (mem_insert_of_mem k),
    fun h => (mem_sdiff.mp (sub h)).2 (mem_insert_self _ _)⟩

private theorem finish (t : ramseyIsTournament o) {A B C : Finset (Fin N)}
    (sA : A ⊆ pool o x y) (sB : B ⊆ pool o y z) (sC : C ⊆ pool o x z)
    (ca : A.card = a) (cb : B.card = b) (cc : C.card = c)
    (ac : Disjoint A C) (bc : Disjoint B C)
    (za : z ∉ A) (xb : x ∉ B) (yc : y ∉ C) : Selected o x y z a b c := by
  have ab : Disjoint A B := disjoint_left.mpr fun _ ha hb =>
    no_reverse t (mem_pool.mp (sA ha)).2 (mem_pool.mp (sB hb)).1
  refine ⟨A,B,C,sA,sB,sC,ca,cb,cc,ab,ac,bc,?_⟩
  intro u hu
  simp only [mem_union] at hu
  rcases hu with (ha|hb)|hc
  · obtain ⟨l,r⟩ := mem_pool.mp (sA ha)
    exact ⟨fun e => t.1 x (e ▸ l),fun e => t.1 y (e ▸ r),fun e => za (e ▸ ha)⟩
  · obtain ⟨l,r⟩ := mem_pool.mp (sB hb)
    exact ⟨fun e => xb (e ▸ hb),fun e => t.1 y (e ▸ l),fun e => t.1 z (e ▸ r)⟩
  · obtain ⟨l,r⟩ := mem_pool.mp (sC hc)
    exact ⟨fun e => t.1 x (e ▸ l),fun e => yc (e ▸ hc),fun e => t.1 z (e ▸ r)⟩

private theorem comparison (t : ramseyIsTournament o) (xy : x ≠ y) :
    deg o x + (pool o y x).card ≤ deg o y + (pool o x y).card + 1 := by
  by_cases h : o x y
  · exact (degree_id t h).le
  · have := degree_id t ((t.2 y x xy.symm).mpr h)
    omega

/-- The restricted pool points towards x and z. It is disjoint from
the pool from x to z, independently of which vertices we use there. -/
private theorem restricted (t : ramseyIsTournament o) (xy : x ≠ y) (xz : x ≠ z)
    (low : deg o z ≤ deg o y) :
    (pool o x y).card ≤ (pool o y x ∩ inN o z).card + (pool o x z).card + 3 := by
  have cover : pool o y x ⊆ (pool o y x ∩ inN o z) ∪ insert z (pool o z x) := by
    intro u hu
    by_cases h : o u z
    · exact mem_union_left _ (mem_inter.mpr ⟨hu,mem_inN.mpr h⟩)
    apply mem_union_right
    by_cases e : u = z
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (mem_pool.mpr ⟨(t.2 z u (Ne.symm e)).mpr h,(mem_pool.mp hu).2⟩)
  have cnt := (card_le_card cover).trans (card_union_le _ _)
  have ins := card_insert_le z (pool o z x)
  have first := comparison t xy.symm
  have last := comparison t xz
  omega

theorem select_three (t : ramseyIsTournament o) (a b c : ℕ)
    (size : N = 4*(a+b+c+3)) :
    ∃ x y z, x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ Selected o x y z a b c := by
  obtain ⟨x,z,w,xz,xw,hi,lo,big⟩ := high_pair t (a+b+c) size
  by_cases high : a+c+1 ≤ (pool o x z).card
  · obtain ⟨y,yx,yz,pa,pb⟩ := middle t (v := z) hi lo a (b+c) (by omega)
    obtain ⟨A,sA,ca,_,za⟩ := choose_free (pool o x y) ∅ z a (by simpa)
    obtain ⟨C,sC,cc,ac,yc⟩ := choose_free (pool o x z) A y c (by omega)
    obtain ⟨B,sB,cb,bc,xb⟩ := choose_free (pool o y z) C x b (by omega)
    exact ⟨x,y,z,yx.symm,yz,xz,finish t sA sB sC ca cb cc ac.symm bc za xb yc⟩
  by_cases low : (pool o x z).card ≤ c
  · have loss := comparison t xz
    have hw := hi w
    obtain ⟨y,yx,yw,pa,pb⟩ := middle t (v := w) hi lo a b (by omega)
    obtain ⟨A,sA,ca,_,za⟩ := choose_free (pool o x y) ∅ w a (by simpa)
    obtain ⟨B,sB,cb,_,xb⟩ := choose_free (pool o y w) ∅ x b (by simpa)
    have u := card_union_le A B
    obtain ⟨C,sC,cc,d,yc⟩ := choose_free (pool o x w) (A ∪ B) y c (by omega)
    exact ⟨x,y,w,yx.symm,yw,xw,finish t sA sB sC ca cb cc
      (d.symm.mono_left subset_union_left) (d.symm.mono_left subset_union_right) za xb yc⟩
  · have wz : w ≠ z := by
      intro eq
      rw [eq] at big
      omega
    have room := restricted t xw xz (lo w)
    obtain ⟨B,Bsub,cb⟩ := exists_subset_card_eq
      (show b ≤ (pool o w x ∩ inN o z).card by omega)
    have sB : B ⊆ pool o w z := by
      intro u hu
      obtain ⟨l,r⟩ := mem_inter.mp (Bsub hu)
      exact mem_pool.mpr ⟨(mem_pool.mp l).1,mem_inN.mp r⟩
    have left (u) (hu : u ∈ B) : o u x := (mem_pool.mp (mem_inter.mp (Bsub hu)).1).2
    obtain ⟨C,sC,cc,_,yc⟩ := choose_free (pool o x z) ∅ w c (by simp; omega)
    obtain ⟨A,sA,ca,ac,za⟩ := choose_free (pool o x w) C z a (by omega)
    have bc : Disjoint B C := disjoint_left.mpr fun u hu hc =>
      no_reverse t (left u hu) (mem_pool.mp (sC hc)).1
    exact ⟨x,w,z,xw,wz,xz,finish t sA sB sC ca cb cc ac bc za (fun h => t.1 x (left x h)) yc⟩

end TriRamsey
