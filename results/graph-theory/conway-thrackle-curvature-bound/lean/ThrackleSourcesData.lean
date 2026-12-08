import ThrackleCoreAssemble

namespace OSP.Thrackle
open scoped BigOperators
universe u v w

def HasTheta288 {V E : Type*} (G : PlaneGraph V E) : Prop :=
  ∃ f : Fin 17 ↪ V,
    (([0,2,1] : List (Fin 17)).map f).IsChain G.Adjacent ∧
    (([0,3,4,5,6,7,8,9,1] : List (Fin 17)).map f).IsChain G.Adjacent ∧
    (([0,10,11,12,13,14,15,16,1] : List (Fin 17)).map f).IsChain G.Adjacent

/-- The part of Filković (2026), Lemma 4.2 used here: the finite cellular
embedding has the indicated Euler characteristic and even face lengths ≥6. -/
def FilkovicEmbedding : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing),
    D.Thrackled → G.Connected →
    (∀ x, 2 ≤ G.degree x) → (∃ x, 3 ≤ G.degree x) →
    ∃ (F : Type w) (cF : Fintype F) (R : Ribbon G F) (chi : ℕ),
      R.HasAdmissibleLengths ∧ R.DualConn ∧
      (Fintype.card V : ℚ) - Fintype.card E + @Fintype.card F cF = chi ∧
      ((chi = 2 ∧ G.Bipartite) ∨ (chi = 1 ∧ ¬ G.Bipartite))

/-- The precise short-cycle implication used from Filković Theorem 1.1
and Song Lemma 2(b). It follows by applying the 16-vertex theorem to
the connected union of the two cycles. -/
def FilkovicShortCycles : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing), D.Thrackled →
      ShortCycleSparsity G.Adjacent

/-- Song §6: the actual theta with internally disjoint branches of lengths
2, 8 and 8 cannot occur as a subgraph of an actual planar thrackle. -/
def SongThetaExclusion : Prop :=
  ∀ {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing), D.Thrackled → ¬HasTheta288 G

namespace Ribbon
variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
  [DecidableEq V] [DecidableEq E] [DecidableEq F]
  {G : PlaneGraph V E} (R : Ribbon G F)

/-- Only the statements of Song's Lemma 2(a,c), Lemma 3 and the proof of
Lemma 4 used in the improvement. No patch property or strengthened
discharging estimate is assumed. The short-side-neighbor statement is
the consequence of Lemma 2 stated at the start of Song §4. -/
structure PublishedSongFacts : Prop where
  simpleVerts : ∀ f, R.len f ≤ 16 → Function.Injective (R.vertex f)
  simpleEdges : ∀ f, R.len f ≤ 16 → Function.Injective (R.edge f)
  octSep : R.OctagonsSeparated
  noOctDec : ∀ s : R.Side, R.IsDecagon s.1 → ¬R.IsOctagon (R.opposite s)
  sharedOctTwelve : ∀ f g, R.len f = 12 → R.IsOctagon g → R.sharedSides f g ≤ 2
  shortFaceNeighbors : R.ShortFaceNeighbors
  facial : R.SongFacialBounds
  shortPairImpliesTheta : ∀ x, G.degree x = 2 → R.longCount x = 0 → HasTheta288 G

end Ribbon

/-- Song's published local statements interpreted on the particular actual
cellular embedding, under the (H) sparsity condition. For source modularity
this is required only for the embedding supplied by the first source premise. -/
def SongEmbeddingFacts : Prop :=
  ∀ {V : Type u} {E : Type v} {F : Type w} [Fintype V] [Fintype E] [Fintype F]
    [DecidableEq V] [DecidableEq E] [DecidableEq F]
    (G : PlaneGraph V E) (D : G.Drawing) (R : Ribbon G F),
    D.Thrackled → G.Connected → R.DualConn → R.HasAdmissibleLengths →
    (∀ x, 2 ≤ G.degree x) → (∃ x, 3 ≤ G.degree x) →
    ShortCycleSparsity G.Adjacent → R.PublishedSongFacts

end OSP.Thrackle
