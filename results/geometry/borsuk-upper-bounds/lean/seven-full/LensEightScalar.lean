import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic
namespace OSP.Borsuk

noncomputable def r8 : ℝ := 2/3
noncomputable def cut0 : ℝ := 1/12
noncomputable def top8 : ℝ := 9/20
noncomputable def low8 : ℝ := 41/100
noncomputable def uniform8 : ℝ := 9999/10000
noncomputable def ax (a : ℝ) : ℝ := 846/1000-(78/100)*a
noncomputable def bx (b : ℝ) : ℝ := 672/1000-(1/8)*b

theorem supporting_line {c d x y : ℝ} (hc : 0 ≤ c) (hy : 0 ≤ y)
    (hdx : 0 ≤ d*x) (hball : x^2+y^2 ≤ r8^2)
    (hbound : r8^2*(1+d^2) ≤ c^2) :
    y ≤ c-d*x := by
  have h1 := mul_le_mul_of_nonneg_left hball (show 0 ≤ 1+d^2 by positivity)
  have h2 : (y+d*x)^2 ≤ c^2 := by nlinarith only [h1,hbound,sq_nonneg (x-d*y)]
  have h3 : 0 ≤ y+d*x := add_nonneg hy hdx
  nlinarith

theorem ax_bound {a u : ℝ} (ha : 0 ≤ a) (hu : 0 ≤ u) (h : a^2+u^2 ≤ r8^2) :
    u ≤ ax a := by
  unfold ax
  exact supporting_line (by norm_num) hu (by positivity) h (by norm_num [r8])

theorem bx_bound {b v : ℝ} (hb : 0 ≤ b) (hv : 0 ≤ v) (h : b^2+v^2 ≤ r8^2) :
    v ≤ bx b := by
  unfold bx
  exact supporting_line (by norm_num) hv (by positivity) h (by norm_num [r8])

theorem bx_steep_bound {b v : ℝ} (hb : cut0 ≤ b) (hv : 0 ≤ v)
    (h : (r8+b)^2+v^2 ≤ 1) :
    v ≤ bx cut0 := by
  have hb' : 0 < b := by linarith [show 0 < cut0 by norm_num [cut0]]
  have hh := mul_le_mul_of_nonneg_right hb (show 0 ≤ b+cut0+2*r8 by norm_num [cut0,r8]; linarith)
  have hi : cut0^2+v^2 ≤ r8^2 := by
    norm_num [r8,cut0] at h hh ⊢
    nlinarith only [h,hh]
  exact bx_bound (by norm_num [cut0]) hv hi

theorem affine_on_interval {m M u v x : ℝ} (h₁ : m ≤ x) (h₂ : x ≤ M) :
    u*x+v ≤ max (u*m+v) (u*M+v) := by
  by_cases hu : 0 ≤ u
  · exact (add_le_add (mul_le_mul_of_nonneg_left h₂ hu) (le_refl v)).trans (le_max_right _ _)
  · exact (add_le_add (mul_le_mul_of_nonpos_left h₁ (by linarith : u ≤ 0)) (le_refl v)).trans (le_max_left _ _)

noncomputable def envelope (mu a b : ℝ) : ℝ :=
  2*r8^2+2*a*b+2*mu*ax a*bx b

theorem envelope_on_rectangle {mu h a b : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ h) (hb : 0 ≤ b) (hb' : b ≤ cut0)
    (h00 : envelope mu 0 0 ≤ uniform8) (hh0 : envelope mu h 0 ≤ uniform8)
    (h0b : envelope mu 0 cut0 ≤ uniform8) (hhb : envelope mu h cut0 ≤ uniform8) :
    envelope mu a b ≤ uniform8 := by
  have haf (z : ℝ) : envelope mu a z ≤ max (envelope mu 0 z) (envelope mu h z) := by
    let u : ℝ := 2*z-2*mu*(78/100)*bx z
    let v : ℝ := 2*r8^2+2*mu*(846/1000)*bx z
    have he (t:ℝ) : envelope mu t z=u*t+v := by dsimp [u,v,envelope,ax]; ring
    rw [he a,he 0,he h]
    exact affine_on_interval ha ha'
  have hbf (z : ℝ) : envelope mu z b ≤ max (envelope mu z 0) (envelope mu z cut0) := by
    let u : ℝ := 2*z-2*mu*ax z*(1/8)
    let v : ℝ := 2*r8^2+2*mu*ax z*(672/1000)
    have he (t:ℝ) : envelope mu z t=u*t+v := by dsimp [u,v,envelope,bx]; ring
    rw [he b,he 0,he cut0]
    exact affine_on_interval hb hb'
  apply (haf b).trans
  exact max_le ((hbf 0).trans (max_le h00 h0b)) ((hbf h).trans (max_le hh0 hhb))

theorem envelope_low {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ low8)
    (hb : 0 ≤ b) (hb' : b ≤ cut0) :
    envelope (61/1000) a b ≤ uniform8 := by
  apply envelope_on_rectangle ha ha' hb hb' <;> norm_num [envelope,r8,low8,cut0,uniform8,ax,bx]

theorem envelope_cross {a b : ℝ} (ha : 0 ≤ a) (ha' : a ≤ top8)
    (hb : 0 ≤ b) (hb' : b ≤ cut0) :
    envelope (1/20) a b ≤ uniform8 := by
  apply envelope_on_rectangle ha ha' hb hb' <;> norm_num [envelope,r8,top8,cut0,uniform8,ax,bx]

theorem opposite_sign_bound {mu h a b u v ip : ℝ}
    (hμ : 0 ≤ mu) (hh : h ≤ r8) (ha : 0 ≤ a) (ha' : a ≤ h)
    (hb : 0 ≤ b) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hU : a^2+u^2 ≤ r8^2) (hV : b^2+v^2 ≤ r8^2) (hV' : (r8+b)^2+v^2 ≤ 1)
    (hip : -mu ≤ ip)
    (he : ∀ a b : ℝ, 0 ≤ a → a ≤ h → 0 ≤ b → b ≤ cut0 → envelope mu a b ≤ uniform8) :
    (a+b)^2+u^2+v^2-2*u*v*ip ≤ uniform8 := by
  have hx := ax_bound ha hu hU
  have hxi : 0 ≤ ax a := hu.trans hx
  have hI := mul_le_mul_of_nonneg_left hip (show 0 ≤ 2*u*v by positivity)
  by_cases hb' : b ≤ cut0
  · have hy := bx_bound hb hv hV
    have hmul := mul_le_mul hx hy hv hxi
    have hm := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2*mu by positivity)
    have he' := he a b ha ha' hb hb'
    unfold envelope at he'
    nlinarith only [hU,hV,hI,hm,he']
  · have hbl : cut0 ≤ b := by linarith
    have hy := bx_steep_bound hbl hv hV'
    have hmul := mul_le_mul hx hy hv hxi
    have hm := mul_le_mul_of_nonneg_left hmul (show 0 ≤ 2*mu by positivity)
    have hn := mul_le_mul_of_nonneg_left hbl (show 0 ≤ r8-a by linarith)
    have he' := he a cut0 ha ha' (by norm_num [cut0]) le_rfl
    unfold envelope at he'
    norm_num [r8,cut0] at *
    nlinarith only [hU,hV',hI,hm,hn,he']

#print axioms envelope_low
#print axioms envelope_cross
#print axioms opposite_sign_bound
end OSP.Borsuk

namespace OSP.Borsuk
noncomputable def dist8 (a b u v ip : ℝ) : ℝ := (a-b)^2+u^2+v^2-2*u*v*ip

def lensScalar (a u : ℝ) : Prop :=
  0 ≤ u ∧ a^2+u^2 ≤ r8^2 ∧ (a-r8)^2+u^2 ≤ 1

theorem lens_pair_from_envelope {mu h a b u v ip : ℝ}
    (hμ : 0 ≤ mu) (hμ' : mu ≤ 61/1000) (hh : h ≤ r8)
    (hA : a ≤ h) (hB : b ≤ h) (ha : lensScalar a u) (hb : lensScalar b v)
    (hip : -mu ≤ ip)
    (he : ∀ a b : ℝ, 0 ≤ a → a ≤ h → 0 ≤ b → b ≤ cut0 → envelope mu a b ≤ uniform8) :
    dist8 a b u v ip ≤ uniform8 := by
  obtain ⟨hu,hU,hU'⟩ := ha
  obtain ⟨hv,hV,hV'⟩ := hb
  by_cases hs : 0 ≤ a*b
  · have hI := mul_le_mul_of_nonneg_left hip (show 0 ≤ 2*u*v by positivity)
    have hvu : 2*u*v ≤ u^2+v^2 := by nlinarith [sq_nonneg (u-v)]
    have hr : u^2+v^2 ≤ 2*r8^2 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hMu := mul_le_mul_of_nonneg_left (hvu.trans hr) hμ
    have hR := mul_le_mul_of_nonneg_right hμ' (show 0 ≤ 2*r8^2 by positivity)
    unfold dist8
    norm_num [r8,uniform8] at *
    nlinarith only [hs,hI,hU,hV,hMu,hR]
  · have hn : a*b < 0 := by linarith
    obtain ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ := mul_neg_iff.mp hn
    · have hv' : (r8+(-b))^2+v^2 ≤ 1 := by linarith only [hV']
      have hv'' : (-b)^2+v^2 ≤ r8^2 := by simpa using hV
      simpa [dist8,sub_eq_add_neg] using opposite_sign_bound hμ hh h₁.le hA (by linarith : 0 ≤ -b)
        hu hv hU hv'' hv' hip he
    · have hu' : (r8+(-a))^2+u^2 ≤ 1 := by linarith only [hU']
      have hu'' : (-a)^2+u^2 ≤ r8^2 := by simpa using hU
      have h := opposite_sign_bound hμ hh h₂.le hB (by linarith : 0 ≤ -a)
        hv hu hV hu'' hu' hip he
      unfold dist8
      nlinarith only [h]

theorem lower_pair8 {a b u v ip : ℝ} (hA : a ≤ low8) (hB : b ≤ low8)
    (ha : lensScalar a u) (hb : lensScalar b v) (hip : -(61/1000:ℝ) ≤ ip) :
    dist8 a b u v ip ≤ uniform8 :=
  lens_pair_from_envelope (by norm_num) le_rfl (by norm_num [low8,r8])
    hA hB ha hb hip (fun _ _ => envelope_low)

theorem cross_pair8 {a b u v ip : ℝ} (hA : a ≤ top8) (hB : b ≤ top8)
    (ha : lensScalar a u) (hb : lensScalar b v) (hip : -(1/20:ℝ) ≤ ip) :
    dist8 a b u v ip ≤ uniform8 :=
  lens_pair_from_envelope (by norm_num) (by norm_num) (by norm_num [top8,r8])
    hA hB ha hb hip (fun _ _ => envelope_cross)

theorem middle_pair8 {a b u v ip : ℝ} (hA : low8 ≤ a) (hB : low8 ≤ b)
    (ha : lensScalar a u) (hb : lensScalar b v) (hip : -(3/5:ℝ) ≤ ip) :
    dist8 a b u v ip ≤ uniform8 := by
  obtain ⟨hu,hU,_⟩ := ha
  obtain ⟨hv,hV,_⟩ := hb
  have hI := mul_le_mul_of_nonneg_left hip (show 0 ≤ 2*u*v by positivity)
  have hL : 0 ≤ low8 := by norm_num [low8]
  have hP : low8^2 ≤ a*b := by
    rw [pow_two]
    exact mul_le_mul hA hB hL (hL.trans hA)
  have hA₂ := pow_le_pow_left₀ hL hA 2
  have hB₂ := pow_le_pow_left₀ hL hB 2
  unfold dist8
  norm_num [r8,low8,uniform8] at *
  nlinarith only [hI,hP,hA₂,hB₂,hU,hV,sq_nonneg (u-v)]

theorem top_pair8 {a b u v ip : ℝ} (hA : top8 ≤ a) (hB : top8 ≤ b)
    (ha : lensScalar a u) (hb : lensScalar b v) (hip : -1 ≤ ip) :
    dist8 a b u v ip ≤ uniform8 := by
  obtain ⟨hu,hU,_⟩ := ha
  obtain ⟨hv,hV,_⟩ := hb
  have hI := mul_le_mul_of_nonneg_left hip (show 0 ≤ 2*u*v by positivity)
  have hT : 0 ≤ top8 := by norm_num [top8]
  have hU₁ : (a-top8)^2+u^2 ≤ r8^2-top8^2 := by nlinarith [mul_le_mul_of_nonneg_left hA hT]
  have hV₁ : (b-top8)^2+v^2 ≤ r8^2-top8^2 := by nlinarith [mul_le_mul_of_nonneg_left hB hT]
  unfold dist8
  norm_num [r8,top8,uniform8] at *
  nlinarith only [hI,hU₁,hV₁,sq_nonneg (u-v),sq_nonneg (a+b-9/10)]

#print axioms lower_pair8
#print axioms cross_pair8
#print axioms middle_pair8
#print axioms top_pair8
end OSP.Borsuk
