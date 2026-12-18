import Pools
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

namespace TriRamsey

variable {m N : ℕ} (internal : Fin m → ℕ) (src dst : Fin m → Fin 3)

private abbrev Slots := Σ i : Fin m, Fin (internal i)

private def kind (t : Slots internal) : Fin 3 :=
  if src t.1 = 1 then 1 else if dst t.1 = 1 then 0 else 2

private abbrev Fiber (k : Fin 3) := {t : Slots internal // kind internal src dst t = k}

def count01 := Fintype.card (Fiber internal src dst 0)
def count12 := Fintype.card (Fiber internal src dst 1)
def count02 := Fintype.card (Fiber internal src dst 2)

theorem counts_sum (_hlt : ∀ i, src i < dst i) :
    count01 internal src dst + count12 internal src dst + count02 internal src dst =
      ∑ i, internal i := by
  have h := Fintype.card_congr (Equiv.sigmaFiberEquiv (kind internal src dst))
  rw [Fintype.card_sigma, Fin.sum_univ_three, Fintype.card_sigma] at h
  simpa only [Fintype.card_fin, count01, count12, count02, Fiber] using h

theorem allocate (hlt : ∀ i, src i < dst i)
    {o : Fin N → Fin N → Prop} {x y z : Fin N} {A B C : Finset (Fin N)}
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z)
    (subA : A ⊆ pool o x y) (subB : B ⊆ pool o y z) (subC : C ⊆ pool o x z)
    (sizeA : count01 internal src dst ≤ A.card)
    (sizeB : count12 internal src dst ≤ B.card)
    (sizeC : count02 internal src dst ≤ C.card)
    (disAB : Disjoint A B) (disAC : Disjoint A C) (disBC : Disjoint B C)
    (avoid : ∀ u ∈ A ∪ B ∪ C, u ≠ x ∧ u ≠ y ∧ u ≠ z) :
    ∃ (p : Fin 3 → Fin N) (q : (Σ i : Fin m, Fin (internal i)) → Fin N),
      Function.Injective p ∧ Function.Injective q ∧ (∀ i t, p i ≠ q t) ∧
      ∀ i j, o (p (src i)) (q ⟨i,j⟩) ∧ o (q ⟨i,j⟩) (p (dst i)) := by
  let p : Fin 3 → Fin N := fun k => if k = 0 then x else if k = 1 then y else z
  let parts : Fin 3 → Finset (Fin N) := fun k => if k = 0 then A else if k = 1 then B else C
  have sizes (k : Fin 3) :
      Fintype.card (Fiber internal src dst k) ≤ Fintype.card ↥(parts k) := by
    rw [Fintype.card_coe]
    fin_cases k
    · exact sizeA
    · exact sizeB
    · exact sizeC
  let pick (k : Fin 3) : Fiber internal src dst k ↪ ↥(parts k) :=
    Classical.choice (Function.Embedding.nonempty_of_card_le (sizes k))
  let tag := kind internal src dst
  let q : Slots internal → Fin N := fun t => (pick (tag t) ⟨t,rfl⟩).val
  have mem (t : Slots internal) : q t ∈ parts (tag t) := (pick (tag t) ⟨t,rfl⟩).property
  have dis (i j : Fin 3) (hne : i ≠ j) : Disjoint (parts i) (parts j) := by
    fin_cases i <;> fin_cases j <;>
      first | exact disAB | exact disAC | exact disBC | exact disAB.symm |
        exact disAC.symm | exact disBC.symm | exact (hne rfl).elim
  have same (t : Slots internal) (k : Fin 3) (h : tag t = k) :
      q t = (pick k ⟨t,h⟩).val := by subst k; rfl
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      first | exact fun _ => rfl | exact fun h => (hxy h).elim | exact fun h => (hyz h).elim |
        exact fun h => (hxz h).elim | exact fun h => (hxy h.symm).elim |
        exact fun h => (hyz h.symm).elim | exact fun h => (hxz h.symm).elim
  · intro s t h
    have eq : tag s = tag t := by
      by_contra hne
      exact Finset.disjoint_left.mp (dis _ _ hne) (mem s) (h.symm ▸ mem t)
    rw [same s _ eq] at h
    exact congrArg Subtype.val ((pick (tag t)).injective (Subtype.ext h))
  · intro i t
    have inc (k : Fin 3) : parts k ⊆ A ∪ B ∪ C := by
      intro u hu
      fin_cases k <;> simp_all only [parts, Fin.isValue, Finset.mem_union] <;> aesop
    obtain ⟨nx,ny,nz⟩ := avoid (q t) (inc _ (mem t))
    fin_cases i
    · exact nx.symm
    · exact ny.symm
    · exact nz.symm
  · intro i j
    have inside := mem (⟨i,j⟩ : Slots internal)
    have cases : src i = 0 ∧ dst i = 1 ∨ src i = 1 ∧ dst i = 2 ∨ src i = 0 ∧ dst i = 2 := by
      have := hlt i
      omega
    change q ⟨i,j⟩ ∈ parts (if src i = 1 then 1 else if dst i = 1 then 0 else 2) at inside
    rcases cases with ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b⟩ <;> rw [a,b] at inside ⊢
    · exact mem_pool.mp (subA inside)
    · exact mem_pool.mp (subB inside)
    · exact mem_pool.mp (subC inside)

end TriRamsey
