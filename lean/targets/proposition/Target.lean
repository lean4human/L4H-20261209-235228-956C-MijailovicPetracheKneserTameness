import Mathlib

/-- Vertices of the Kneser graph on an n-element ground set. -/
abbrev KneserTameness.Vertex (n k : ℕ) :=
  {A : Finset (Fin n) // A.card = k}

/-- Two vertices are adjacent exactly when their subsets are disjoint. -/
def KneserTameness.graph {n k : ℕ} (hk : 0 < k) :
    SimpleGraph (KneserTameness.Vertex n k) where
  Adj A B := Disjoint A.val B.val
  symm := ⟨by
    intro _ _ h
    exact disjoint_comm.mp h⟩
  loopless := ⟨fun A h => by
    have hEmpty : A.val = ∅ := disjoint_self.mp h
    have hZero : k = 0 := by simpa [hEmpty] using A.property.symm
    exact (Nat.ne_of_gt hk) hZero⟩

def KneserTameness.gammaStar {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  {u | G.Adj x u ∧ G.dist u y = G.dist x y}

def KneserTameness.gammaPlus {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  {u | G.Adj x u ∧ G.dist u y = G.dist x y + 1}

/-- Restrict the first set to vertices with a witness in the second. -/
def KneserTameness.withWitness {V : Type*} (G : SimpleGraph V)
    (left right : Set V) (d : ℕ) : Set V :=
  {u | u ∈ left ∧ ∃ w ∈ right, G.dist u w = d}

def KneserTameness.gammaMinus {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  KneserTameness.withWitness G (KneserTameness.gammaStar G x y)
    (KneserTameness.gammaStar G y x) (G.dist x y - 1)

def KneserTameness.gammaZero {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  KneserTameness.withWitness G (KneserTameness.gammaPlus G x y)
    (KneserTameness.gammaPlus G y x) (G.dist x y)

def KneserTameness.gammaOne {V : Type*} (G : SimpleGraph V) (x y : V) : Set V :=
  KneserTameness.withWitness G
    (KneserTameness.gammaPlus G x y \ KneserTameness.gammaZero G x y)
    (KneserTameness.gammaPlus G y x \ KneserTameness.gammaZero G y x)
    (G.dist x y + 1)

/-- A perfect matching between the tagged sides of a layer bipartite graph. -/
def KneserTameness.LayerMatching {V : Type*} (G : SimpleGraph V)
    (left right : Set V) (d : ℕ) : Prop :=
  ∃ e : (↥left) ≃ (↥right), ∀ u : left, G.dist u.val (e u).val = d

/-- Definition 5.1, in the equivalent form of Lemma 5.2. -/
def KneserTameness.TameAt {V : Type*} (G : SimpleGraph V) (x y : V) : Prop :=
  Nat.card (G.neighborSet x) = Nat.card (G.neighborSet y) ∧
  KneserTameness.LayerMatching G (KneserTameness.gammaMinus G x y)
    (KneserTameness.gammaMinus G y x) (G.dist x y - 1) ∧
  KneserTameness.LayerMatching G (KneserTameness.gammaZero G x y)
    (KneserTameness.gammaZero G y x) (G.dist x y) ∧
  KneserTameness.LayerMatching G (KneserTameness.gammaOne G x y)
    (KneserTameness.gammaOne G y x) (G.dist x y + 1)

/-- The tameness classification in Mijailovic–Petrache Question 9.1. -/
def wishpool_target_prop : Prop :=
  ∀ n k : ℕ, ∀ (hmin : 2 * k + 1 ≤ n) (hmax : n ≤ 3 * k - 2),
    (∀ A B : KneserTameness.Vertex n k, A ≠ B →
      KneserTameness.TameAt (KneserTameness.graph (by omega : 0 < k)) A B) ↔
    n - 2 * k = 1 ∨ (n - 2 * k = 2 ∧ k % 4 ≠ 3)
