-- trureturing-ref: 2ba7a2390c14cf5bbb1edb249fd808df0838f758
import Target
import D5.S3.Combinatorics.Graph.Kneser.Transport

open D5.S3.Combinatorics.Graph.Kneser
open D5.S3.Combinatorics.Graph.Kneser.MatchingLayers
open D5.S3.Combinatorics.Graph.Kneser.Transport

/-- The adjacency relation across the two tagged parts is the target distance test. -/
private theorem layerMatching_iff_perfectMatching {V : Type*} (G : SimpleGraph V)
    (x y : V) (i : Layer) :
    KneserTameness.LayerMatching G (layerSet G x y i) (layerSet G y x i) (target G x y i) ↔
      LayerPerfectMatching G x y i :=
  (layerPerfectMatching_iff_equiv G x y i).symm

/-- Both predicates require equal degrees and a perfect matching on each of the three layers. -/
private theorem tameAt_iff_matchingTameAt {V : Type*} (G : SimpleGraph V) (x y : V) :
    KneserTameness.TameAt G x y ↔ MatchingLayers.TameAt G x y := by
  unfold KneserTameness.TameAt MatchingLayers.TameAt
  constructor
  · rintro ⟨hdeg, hminus, hzero, hone⟩
    refine ⟨hdeg, fun i => ?_⟩
    cases i with
    | neg => exact (layerMatching_iff_perfectMatching G x y .neg).mp hminus
    | zero => exact (layerMatching_iff_perfectMatching G x y .zero).mp hzero
    | one => exact (layerMatching_iff_perfectMatching G x y .one).mp hone
  · rintro ⟨hdeg, hmatching⟩
    exact ⟨hdeg,
      (layerMatching_iff_perfectMatching G x y .neg).mpr (hmatching .neg),
      (layerMatching_iff_perfectMatching G x y .zero).mpr (hmatching .zero),
      (layerMatching_iff_perfectMatching G x y .one).mpr (hmatching .one)⟩

private theorem tameAt_iff_sourceTameAt {n k : ℕ} (hk : 0 < k)
    (hn : 2 * k < n) (A B : KneserTameness.Vertex n k) (hne : A ≠ B) :
    KneserTameness.TameAt (KneserTameness.graph hk) A B ↔
      SourceTameAt (graph hk) A B := by
  have hgraph : KneserTameness.graph (n := n) (k := k) hk = graph hk := rfl
  rw [hgraph]
  exact (tameAt_iff_matchingTameAt (graph hk) A B).trans
    (sourceTameAt_iff_tameAt (graph hk) A B hne (reachable hk hn A B)).symm

theorem wishpool_solution : wishpool_target_prop := by
  intro n k hmin hmax
  have hk : 0 < k := by omega
  have hn : 2 * k < n := by omega
  have hbridge :
      (∀ A B : KneserTameness.Vertex n k, A ≠ B →
        KneserTameness.TameAt (KneserTameness.graph hk) A B) ↔
      (∀ A B : Vertex n k, A ≠ B → SourceTameAt (graph hk) A B) := by
    exact forall_congr' fun A => forall_congr' fun B =>
      forall_congr' fun hne => tameAt_iff_sourceTameAt hk hn A B hne
  exact hbridge.trans (by simpa only [width] using
    (kneser_sourceTame_iff hmin hmax))
