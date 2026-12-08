import ThrackleAccounting
import ThrackleBiregular
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Sum

namespace OSP.Thrackle
namespace Ribbon
open scoped BigOperators
variable {V E F : Type*} [DecidableEq V] [Fintype E] {G : PlaneGraph V E} (R : Ribbon G F)

noncomputable def sideFiberEquiv (e : E) : Bool ≃ {s : R.Side // R.edgeAt s = e} := by
  classical
  let a : R.Side := Classical.choose (R.edge_appears e)
  have ha : R.edgeAt a = e := Classical.choose_spec (R.edge_appears e)
  have hb : R.edgeAt (R.other a) = e := by
    rw [← ha]
    exact (R.other_edge_fiber _ _).mpr (Or.inr rfl)
  let f : Bool → {s : R.Side // R.edgeAt s = e} :=
    fun b => if b then ⟨R.other a,hb⟩ else ⟨a,ha⟩
  apply Equiv.ofBijective f
  constructor
  · intro b c h
    cases b <;> cases c <;> try rfl
    · exact (R.other_fixed_free a ((congrArg Subtype.val h).symm)).elim
    · exact (R.other_fixed_free a (congrArg Subtype.val h)).elim
  · intro s
    have h : R.edgeAt s.val = R.edgeAt a := s.property.trans ha.symm
    rcases (R.other_edge_fiber _ _).mp h with hh|hh
    · exact ⟨false,Subtype.ext hh.symm⟩
    · exact ⟨true,Subtype.ext hh.symm⟩

theorem sum_face_lengths [Fintype F] :
    (∑ f, R.len f) = 2 * Fintype.card E := by
  classical
  letI (f : F) : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  letI (e : E) : Fintype {s : R.Side // R.edgeAt s = e} := Fintype.ofFinite _
  have hs : Fintype.card R.Side = ∑ f, R.len f := by
    change Fintype.card (Σ f : F, ZMod (R.len f)) = _
    simp [ZMod.card]
  rw [← hs, ← Fintype.card_congr (Equiv.sigmaFiberEquiv R.edgeAt),Fintype.card_sigma]
  have h2 (e : E) : Fintype.card {s : R.Side // R.edgeAt s = e} = 2 :=
    (Fintype.card_congr (R.sideFiberEquiv e).symm).trans (by decide)
  simp [h2,mul_comm]

noncomputable def cornersAt (v : V) (f : F) : ℕ :=
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  letI : Fintype (ZMod (R.len f)) := inferInstance
  (Finset.univ.filter fun k => R.vertex f k = v).card

theorem cornersAt_eq_card (v : V) (f : F) :
    Nat.card {k : ZMod (R.len f) // R.vertex f k = v} = R.cornersAt v f := by
  classical
  letI : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  letI : Fintype {k : ZMod (R.len f) // R.vertex f k = v} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  rfl

theorem long_corner_count_le_degree [Fintype F] (L : Finset F) (v : V)
    (hv : 0 < G.degree v) : (∑ f ∈ L, R.cornersAt v f) ≤ G.degree v := by
  classical
  letI (f : F) : NeZero (R.len f) := ⟨(R.positive f).ne'⟩
  letI : NeZero (G.degree v) := ⟨hv.ne'⟩
  letI (f : L) : Fintype {k : ZMod (R.len f.val) // R.vertex f.val k = v} := Fintype.ofFinite _
  let X := Σ f : L, {k : ZMod (R.len f.val) // R.vertex f.val k = v}
  let y (x : X) := R.corners ⟨x.1.val,x.2.val⟩
  have hy (x : X) : (y x).1 = v := (R.corner_vertex _ _).trans x.2.property
  let z (x : X) : ZMod (G.degree v) := hy x ▸ (y x).2
  have hbuild (w : Σ q : V, ZMod (G.degree q)) (hw : w.1 = v) :
      (⟨v, hw ▸ w.2⟩ : Σ q : V, ZMod (G.degree q)) = w := by
    cases w with
    | mk a b =>
      change a = v at hw
      cases hw
      rfl
  have hzy (x : X) : (⟨v,z x⟩ : Σ q : V, ZMod (G.degree q)) = y x :=
    hbuild _ (hy x)
  have hz : Function.Injective z := by
    intro x x' he
    have hp := congrArg (fun t => (⟨v,t⟩ : Σ q : V, ZMod (G.degree q))) he
    rw [hzy,hzy] at hp
    have hh := R.corners.injective hp
    have hf : x.1 = x'.1 := Subtype.ext (congrArg Sigma.fst hh)
    cases x with
    | mk f a =>
      cases x' with
      | mk f' b =>
        change f = f' at hf
        subst f'
        have hk : a.val = b.val := by simpa using hh
        rw [Subtype.ext hk]
  have hcard := Fintype.card_le_of_injective z hz
  change Fintype.card X ≤ _ at hcard
  rw [Fintype.card_sigma,ZMod.card] at hcard
  rw [← Finset.sum_coe_sort]
  convert hcard using 1
  apply Finset.sum_congr rfl
  intro f _
  rw [← R.cornersAt_eq_card, Nat.card_eq_fintype_card]

#print axioms OSP.Thrackle.Ribbon.sum_face_lengths
#print axioms OSP.Thrackle.Ribbon.long_corner_count_le_degree
end Ribbon
end OSP.Thrackle
