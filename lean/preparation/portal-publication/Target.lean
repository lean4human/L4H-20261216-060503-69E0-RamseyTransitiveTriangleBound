import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

abbrev ramseySubdivisionVertex (n m : ℕ) (internal : Fin m → ℕ) :=
  Sum (Fin n) (Σ a : Fin m, Fin (internal a))

def ramseySubdivisionWalkVertex {n m : ℕ} {internal : Fin m → ℕ}
    (src dst : Fin m → Fin n) (arc : Fin m) (j : ℕ) :
    ramseySubdivisionVertex n m internal :=
  if j = 0 then Sum.inl (src arc)
  else if h : j - 1 < internal arc then Sum.inr ⟨arc, ⟨j - 1, h⟩⟩
  else Sum.inl (dst arc)

def ramseyIsTournament {N : ℕ} (orient : Fin N → Fin N → Prop) : Prop :=
  (∀ a, ¬ orient a a) ∧ (∀ a b, a ≠ b → (orient a b ↔ ¬ orient b a))

def ramseyContainsSubdivision {n m N : ℕ} (internal : Fin m → ℕ)
    (src dst : Fin m → Fin n) (orient : Fin N → Fin N → Prop) : Prop :=
  ∃ embed : ramseySubdivisionVertex n m internal ↪ Fin N,
    ∀ (arc : Fin m) (j : ℕ), j < internal arc + 1 →
      orient (embed (ramseySubdivisionWalkVertex src dst arc j))
        (embed (ramseySubdivisionWalkVertex src dst arc (j + 1)))

def ramseyTheoremOneTwo : Prop :=
  ∀ (n m : ℕ) (src dst : Fin m → Fin n), (∀ arc, src arc < dst arc) →
    ∀ orient : Fin (26 * n + 546 * m) → Fin (26 * n + 546 * m) → Prop,
      ramseyIsTournament orient → ramseyContainsSubdivision (fun _ => 1) src dst orient

def ramseyTheoremOneThree : Prop :=
  ∀ (n m : ℕ) (internal : Fin m → ℕ) (src dst : Fin m → Fin n),
    (∀ arc, 1 ≤ internal arc) → (∀ arc, src arc < dst arc) →
      let cutoff := 546 * (n + Finset.univ.sum internal)
      ∀ orient : Fin cutoff → Fin cutoff → Prop, ramseyIsTournament orient →
        ramseyContainsSubdivision internal src dst orient

theorem ramsey_subdivision_vertex_count (n m : ℕ) (internal : Fin m → ℕ) :
    Fintype.card (ramseySubdivisionVertex n m internal) = n + Finset.univ.sum internal := by
  simp [ramseySubdivisionVertex, Fintype.card_sum, Fintype.card_sigma]


def ramseyPaleyObstruction : Prop :=
  ∀ j : ℕ, 0 < j →
    let k := (3 ^ (2 * j + 1) - 3) / 4
    ∃ orient : Fin (4 * k + 3) → Fin (4 * k + 3) → Prop,
      ramseyIsTournament orient ∧
        ¬ ramseyContainsSubdivision (n := 2) (m := k + 2) (fun _ => 1)
          (fun _ => 0) (fun _ => 1) orient

def ramseyTransitiveTriangleBound : Prop :=
  ∀ (m : ℕ) (internal : Fin m → ℕ) (src dst : Fin m → Fin 3),
    (∀ arc, 1 ≤ internal arc) → (∀ arc, src arc < dst arc) →
    (∀ i j, i < j → ∃ arc, src arc = i ∧ dst arc = j) →
    let cutoff := 4 * (3 + Finset.univ.sum internal)
    ∀ orient : Fin cutoff → Fin cutoff → Prop, ramseyIsTournament orient →
      ramseyContainsSubdivision internal src dst orient

def ramseyOrientedStarBound : Prop :=
  ∀ (n m : ℕ) (internal : Fin m → ℕ) (src dst : Fin m → Fin n),
    (∀ arc, 1 ≤ internal arc) → (∀ arc, src arc < dst arc) →
    (∃ center : Fin n, (∀ arc, src arc = center ∨ dst arc = center) ∧
      (∀ i, i ≠ center → ∃ arc, (src arc = i ∧ dst arc = center) ∨
        (src arc = center ∧ dst arc = i))) →
    let cutoff := 4 * (n + Finset.univ.sum internal)
    ∀ orient : Fin cutoff → Fin cutoff → Prop, ramseyIsTournament orient →
      ramseyContainsSubdivision internal src dst orient

def wishpool_target_prop : Prop := ramseyTransitiveTriangleBound
