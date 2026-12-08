import BarkerDynamics
import Mathlib.Topology.Instances.AddCircle.Real

open Set Function
namespace OSP.Barker
namespace LiftPair
variable (P : LiftPair)

abbrev Circle := AddCircle P.T
def proj (x : ℝ) : P.Circle := x

theorem proj_eq_iff (x y : ℝ) : P.proj x = P.proj y ↔ ∃ k : ℤ, x = y+k*P.T := by
  change (x : AddCircle P.T) = (y : AddCircle P.T) ↔ _
  rw [← sub_eq_zero,← AddCircle.coe_sub,AddCircle.coe_eq_zero_iff]
  simp only [zsmul_eq_mul]
  refine exists_congr (fun k => ?_)
  constructor <;> intro h <;> linarith

theorem F_respects {x y : ℝ} (h : P.proj x = P.proj y) : P.proj (P.F x) = P.proj (P.F y) := by
  obtain ⟨k,rfl⟩ := (P.proj_eq_iff x y).mp h
  exact (P.proj_eq_iff _ _).mpr ⟨k,P.translate_F y k⟩

theorem G_respects {x y : ℝ} (h : P.proj x = P.proj y) : P.proj (P.G x) = P.proj (P.G y) := by
  obtain ⟨k,rfl⟩ := (P.proj_eq_iff x y).mp h
  exact (P.proj_eq_iff _ _).mpr ⟨k,P.translate_G y k⟩

def Fcirc : P.Circle → P.Circle :=
  Quotient.lift (fun x => P.proj (P.F x)) (fun x y h => P.F_respects (Quotient.sound h))

def Gcirc : P.Circle → P.Circle :=
  Quotient.lift (fun x => P.proj (P.G x)) (fun x y h => P.G_respects (Quotient.sound h))

theorem circ_agree_iff (x : ℝ) : P.Fcirc (P.proj x) = P.Gcirc (P.proj x) ↔ P.F x=P.G x := by
  change P.proj (P.F x) = P.proj (P.G x) ↔ _
  rw [P.proj_eq_iff]
  constructor
  · rintro ⟨k,hk⟩
    have h1 : (-1:ℝ)<k := by
      have hh : -P.T < (k:ℝ)*P.T := by linarith [(P.F_disp x).1,(P.G_disp x).2,P.T_pos]
      apply lt_of_mul_lt_mul_right _ P.T_pos.le
      linarith
    have h2 : (k:ℝ)<1 := by
      have hh : (k:ℝ)*P.T < P.T := by linarith [(P.F_disp x).2,(P.G_disp x).1,P.T_pos]
      apply lt_of_mul_lt_mul_right _ P.T_pos.le
      linarith
    have hk0 : k = 0 := by
      have h1' : (-1:ℤ)<k := by exact_mod_cast h1
      have h2' : k<1 := by exact_mod_cast h2
      omega
    simpa [hk0] using hk
  · intro h
    exact ⟨0,by simpa⟩

def mismatch : Set P.Circle := {x | P.Fcirc x ≠ P.Gcirc x}

theorem gap_image_component {a b x : ℝ} (h : P.IsGap a b) (hx : x ∈ Ioo a b) :
    connectedComponentIn P.mismatch (P.proj x) = P.proj '' Ioo a b := by
  let U := P.proj '' Ioo a b
  have hUc : IsOpen U := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hc : Continuous P.proj := AddCircle.continuous_mk' P.T
  have hn : P.proj x ∈ U := mem_image_of_mem _ hx
  have hUsub : U ⊆ P.mismatch := by
    rintro _ ⟨z,hz,rfl⟩
    exact fun he => h.2.2.2 z hz ((P.circ_agree_iff z).mp he)
  apply Subset.antisymm
  · apply isPreconnected_connectedComponentIn.subset_of_closure_inter_subset hUc
    · exact ⟨P.proj x,mem_connectedComponentIn (hUsub hn),hn⟩
    · intro y hy
      have hcompact : IsCompact (P.proj '' Icc a b) := isCompact_Icc.image hc
      have hcl : closure U ⊆ P.proj '' Icc a b :=
        closure_minimal (image_mono Ioo_subset_Icc_self) hcompact.isClosed
      obtain ⟨z,hz,rfl⟩ := hcl hy.1
      have hm := connectedComponentIn_subset _ _ hy.2
      have hdis : P.F z ≠ P.G z := fun he => hm ((P.circ_agree_iff z).mpr he)
      have hza : a<z := hz.1.lt_of_ne (by intro he; subst z; exact hdis h.2.1)
      have hzb : z<b := hz.2.lt_of_ne (by intro he; subst z; exact hdis h.2.2.1)
      exact mem_image_of_mem _ ⟨hza,hzb⟩
  · exact (isPreconnected_Ioo.image _ hc.continuousOn).subset_connectedComponentIn hn hUsub

theorem Fcirc_iter (x : ℝ) (n : ℕ) : (P.Fcirc^[n]) (P.proj x) = P.proj ((P.F^[n]) x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply']; rfl

theorem returns_iff_circle (a : ℝ) (n : ℕ) : P.Returns a n ↔ (P.Fcirc^[n]) (P.proj a)=P.proj a := by
  rw [P.Fcirc_iter,P.proj_eq_iff]
  rfl

theorem Fcirc_gap_image {a b : ℝ} (h : P.IsGap a b) :
    P.Fcirc '' (P.proj '' Ioo a b) = P.proj '' Ioo (P.F a) (P.F b) := by
  rw [image_image]
  change (P.proj ∘ P.F) '' Ioo a b = _
  calc
    _ = P.proj '' (P.F '' Ioo a b) := (image_image P.proj P.F _).symm
    _ = _ := by rw [P.F.image_Ioo]

/-- Returning an actual component under the actual circle iterates is equivalent
to returning its left endpoint. -/
theorem component_returns_iff {a b : ℝ} (h : P.IsGap a b) (n : ℕ) :
    (P.Fcirc^[n]) '' (P.proj '' Ioo a b) = P.proj '' Ioo a b ↔ P.Returns a n := by
  have hIm : (P.Fcirc^[n]) '' (P.proj '' Ioo a b) = P.proj '' Ioo ((P.F^[n]) a) ((P.F^[n]) b) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [iterate_succ',comp_apply,← image_image,ih]
      exact P.Fcirc_gap_image (P.gap_iter h n)
  rw [hIm]
  constructor
  · intro he
    let x := (((P.F^[n]) a)+((P.F^[n]) b))/2
    have hnx := (P.gap_iter h n).1
    have hx : x ∈ Ioo ((P.F^[n]) a) ((P.F^[n]) b) :=
      ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
    have hm : P.proj x ∈ P.proj '' Ioo a b := he ▸ mem_image_of_mem _ hx
    obtain ⟨z,hz,heq⟩ := hm
    obtain ⟨k,hk⟩ := (P.proj_eq_iff _ _).mp heq.symm
    have hz' : x ∈ Ioo (a+k*P.T) (b+k*P.T) := ⟨by linarith [hz.1],by linarith [hz.2]⟩
    have hc := P.gap_translate k h
    have hn := P.gap_iter h n
    refine ⟨k,?_⟩
    rcases lt_trichotomy ((P.F^[n]) a) (a+k*P.T) with lh|eh|gh
    · exact False.elim (hz'.1.not_ge (le_trans hx.2.le (P.gap_ordered hn hc lh)))
    · exact eh
    · exact False.elim (hx.1.not_ge (le_trans hz'.2.le (P.gap_ordered hc hn gh)))
  · rintro ⟨k,hk⟩
    have hb := P.endpoint_return h hk
    rw [hk,hb]
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x-k*P.T,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      exact (P.proj_eq_iff _ _).mpr ⟨-k,by push_cast; ring⟩
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x+k*P.T,⟨by linarith [hx.1],by linarith [hx.2]⟩,?_⟩
      exact (P.proj_eq_iff _ _).mpr ⟨k,rfl⟩

#print axioms gap_image_component
#print axioms component_returns_iff
end LiftPair
end OSP.Barker
