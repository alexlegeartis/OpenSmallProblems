import ThrackleSourcesData
import ThrackleMain

namespace OSP.Thrackle
universe u v w

theorem core_from_published_sources
    (hEmbed : FilkovicEmbedding.{u,v,w}) (hSparse : FilkovicShortCycles.{u,v})
    (hLocal : SongEmbeddingFacts.{u,v,w}) (hTheta : SongThetaExclusion.{u,v}) :
    CoreBound.{u,v} := by
  intro V E _ _ _ G D k hd hc hk hmin hnoncycle
  classical
  obtain ⟨F, cF, R, chi, hLen, hDual, hEuler, hChi⟩ := hEmbed G D hd hc hmin hnoncycle
  letI : Fintype F := cF
  have hSP : ShortCycleSparsity G.Adjacent := hSparse G D hd
  have hFacts := hLocal G D R hd hc hDual hLen hmin hnoncycle hSP
  have hpay (x : V) (hx : G.degree x = 2) : 0 < R.longCount x := by
    apply Nat.pos_of_ne_zero
    intro hh
    exact hTheta G D hd (hFacts.shortPairImpliesTheta x hx hh)
  have hkchi : k ≤ chi := by
    rcases hk with hk|⟨hk,hb⟩
    · rcases hChi with ⟨hh,_⟩|⟨hh,_⟩ <;> omega
    · rcases hChi with ⟨hh,_⟩|⟨_,hn⟩
      · omega
      · exact (hn hb).elim
  have h := R.actual_ribbon_bound chi hFacts.facial hLen hmin hc hFacts.simpleVerts
    hFacts.simpleEdges hFacts.octSep hSP hFacts.noOctDec hFacts.sharedOctTwelve
    hFacts.shortFaceNeighbors hpay hEuler
  rcases h with h | h
  · exact Or.inl h
  · right
    have hkchi' : (k : ℚ) ≤ chi := by exact_mod_cast hkchi
    linarith

/-- The published improvement for an arbitrary finite plane thrackle drawing.
The only mathematical parameters outside Mathlib are Filković (2026) and
Song (2026) in the parameter types stated in ThrackleSourcesData.lean. -/
theorem thrackle_curvature_bound
    (hEmbed : FilkovicEmbedding.{u,v,w}) (hSparse : FilkovicShortCycles.{u,v})
    (hLocal : SongEmbeddingFacts.{u,v,w}) (hTheta : SongThetaExclusion.{u,v})
    {V : Type u} {E : Type v} [Fintype V] [Fintype E] [DecidableEq V]
    (G : PlaneGraph V E) (D : G.Drawing) (k : ℕ) (hD : D.Thrackled)
    (hk : k = 1 ∨ (k = 2 ∧ G.Bipartite)) :
    (Fintype.card E : ℤ) ≤ ⌊max ((6 * Fintype.card V : ℚ)/5)
      (((256 * Fintype.card V : ℚ)-265*k)/206)⌋ :=
  thrackle_floor_from_core (core_from_published_sources hEmbed hSparse hLocal hTheta)
    G D k hD hk

#print axioms OSP.Thrackle.core_from_published_sources
#print axioms OSP.Thrackle.thrackle_curvature_bound
end OSP.Thrackle
