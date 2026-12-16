import Mathlib.Computability.RE
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Relation

abbrev Facets37161 := Finset (Finset ℕ)
abbrev Code37161 := List (List ℕ)

def read37161 (w : Code37161) : Facets37161 :=
  (w.map List.toFinset).toFinset

def move37161 (d : ℕ) (K L : Facets37161) : Prop :=
  ∃ (A B : Finset ℕ) (C : Facets37161),
    A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧ A.card + B.card = d + 2 ∧
    (∀ t ∈ C, ¬ A ⊆ t ∧ ¬ B ⊆ t) ∧
    K = C ∪ B.image (fun b => (A ∪ B).erase b) ∧
    L = C ∪ A.image (fun a => (A ∪ B).erase a)

def sphere37161 (d : ℕ) (K : Facets37161) : Prop :=
  ∃ s : Finset ℕ, s.card = d + 2 ∧
    Relation.ReflTransGen (move37161 d) K (s.image fun v => s.erase v)

def closed37161 (d : ℕ) (K : Facets37161) : Prop :=
  K.Nonempty ∧ (∀ t ∈ K, t.card = d + 1) ∧
    ∀ v ∈ K.biUnion id, sphere37161 (d - 1)
      ((K.filter fun t => v ∈ t).image fun t => t.erase v)

def recognize37161 (d : ℕ) (Q : Facets37161 → Prop) : Prop :=
  ∃ p : Code37161 → Prop, ComputablePred p ∧
    ∀ w, closed37161 d (read37161 w) → (p w ↔ Q (read37161 w))

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 5 ≤ d → ¬ recognize37161 d (sphere37161 d)