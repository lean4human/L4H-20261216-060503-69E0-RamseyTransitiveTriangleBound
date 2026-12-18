import Target
import Mathlib.Data.List.Chain
import Mathlib.Data.List.FinRange

namespace TriRamsey

section
variable {α : Type} {R : α → α → Prop}

/-- Insert a vertex somewhere after the specified first vertex of a directed path. -/
private theorem insert_after (t : ∀ x y, x ≠ y → R x y ∨ R y x)
    {x y : α} {l : List α} (h : (y :: l).IsChain R) (yx : R y x) (fresh : x ∉ l) :
    ∃ m, m.Perm (x :: l) ∧ (y :: m).IsChain R := by
  induction l generalizing y with
  | nil => exact ⟨[x],.refl _,by simpa using yx⟩
  | cons z l ih =>
    have chain := List.isChain_cons_cons.mp h
    simp only [List.mem_cons,not_or] at fresh
    rcases t x z fresh.1 with xz|zx
    · exact ⟨x :: z :: l,.refl _,List.isChain_cons_cons.mpr
        ⟨yx,List.isChain_cons_cons.mpr ⟨xz,chain.2⟩⟩⟩
    · obtain ⟨m,perm,step⟩ := ih chain.2 zx fresh.2
      exact ⟨z :: m,(perm.cons z).trans (.swap _ _ _),
        List.isChain_cons_cons.mpr ⟨chain.1,step⟩⟩

private theorem ordered (t : ∀ x y, x ≠ y → R x y ∨ R y x)
    {l : List α} (nd : l.Nodup) : ∃ m : List α, m.Perm l ∧ m.IsChain R := by
  induction l with
  | nil => exact ⟨[],.refl _,by simp⟩
  | cons x l ih =>
    rw [List.nodup_cons] at nd
    obtain ⟨m,perm,step⟩ := ih nd.2
    have fresh : x ∉ m := fun hx => nd.1 (perm.mem_iff.mp hx)
    cases m with
    | nil => exact ⟨[x],perm.cons x,by simp⟩
    | cons y m =>
      simp only [List.mem_cons,not_or] at fresh
      rcases t x y fresh.1 with xy|yx
      · exact ⟨x :: y :: m,perm.cons x,List.isChain_cons_cons.mpr ⟨xy,step⟩⟩
      · obtain ⟨w,hw,edge⟩ := insert_after t step yx fresh.2
        exact ⟨y :: w,((hw.cons y).trans (.swap _ _ _)).trans (perm.cons x),edge⟩

end

private theorem redei {k : ℕ} (R : Fin k → Fin k → Prop)
    (t : ∀ x y, x ≠ y → R x y ∨ R y x) :
    ∃ f : Fin k → Fin k, Function.Injective f ∧
      ∀ j : ℕ, ∀ h : j + 1 < k, R (f ⟨j,by omega⟩) (f ⟨j+1,h⟩) := by
  obtain ⟨l,perm,ch⟩ := ordered t (List.nodup_finRange k)
  have len : l.length = k := by simpa using perm.length_eq
  have inj := List.nodup_iff_injective_get.mp (perm.nodup_iff.mpr (List.nodup_finRange k))
  refine ⟨fun i => l.get ⟨i.val,by omega⟩,?_,?_⟩
  · intro i j eq
    exact Fin.ext (congrArg (fun x : Fin l.length => x.val) (inj eq))
  · intro j hj
    exact List.isChain_iff_getElem.mp ch j (by omega)

theorem route {N m : ℕ} {o : Fin N → Fin N → Prop} (t : ramseyIsTournament o)
    {internal : Fin m → ℕ} {src dst : Fin m → Fin 3} (pos : ∀ i, 1 ≤ internal i)
    (p : Fin 3 → Fin N) (hp : Function.Injective p)
    (q : (Σ i : Fin m, Fin (internal i)) → Fin N) (hq : Function.Injective q)
    (avoid : ∀ i j, q i ≠ p j)
    (legs : ∀ i j, o (p (src i)) (q ⟨i,j⟩) ∧ o (q ⟨i,j⟩) (p (dst i))) :
    ramseyContainsSubdivision internal src dst o := by
  have order (i : Fin m) := redei (k := internal i)
    (fun x y => o (q ⟨i,x⟩) (q ⟨i,y⟩)) (by
      intro x y ne
      have diff : q ⟨i,x⟩ ≠ q ⟨i,y⟩ := fun he =>
        ne (eq_of_heq (Sigma.mk.inj (hq he)).2)
      exact or_iff_not_imp_left.mpr fun h => (t.2 _ _ diff.symm).mpr h)
  choose f inj edges using order
  let g : (Σ i : Fin m, Fin (internal i)) → Fin N :=
    fun a => q ⟨a.1,f a.1 a.2⟩
  have gi : Function.Injective g := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have same := hq eq
    have ij : i = j := congrArg Sigma.fst same
    subst j
    exact congrArg (Sigma.mk i) (inj i (eq_of_heq (Sigma.mk.inj same).2))
  have emb : Function.Injective (Sum.elim p g) := by
    rintro (x|x) (y|y) eq
    · exact congrArg Sum.inl (hp eq)
    · exact (avoid _ x eq.symm).elim
    · exact (avoid _ y eq).elim
    · exact congrArg Sum.inr (gi eq)
  refine ⟨⟨Sum.elim p g,emb⟩,?_⟩
  intro i j hj
  have hj0 := pos i
  cases j with
  | zero =>
    simp only [ramseySubdivisionWalkVertex, ↓reduceIte, Nat.reduceEqDiff,
      show 0 < internal i by omega, Function.Embedding.coeFn_mk,Sum.elim_inl]
    exact (legs i (f i ⟨0,by omega⟩)).1
  | succ j =>
    have first : j < internal i := by omega
    by_cases last : j+1 < internal i
    · simp only [ramseySubdivisionWalkVertex,Nat.succ_ne_zero,Nat.add_sub_cancel,
        first,last,↓reduceIte,Function.Embedding.coeFn_mk]
      exact edges i j last
    · simp only [ramseySubdivisionWalkVertex,Nat.succ_ne_zero,Nat.add_sub_cancel,
        first,last,↓reduceIte,Function.Embedding.coeFn_mk]
      exact (legs i (f i ⟨j,first⟩)).2

end TriRamsey
