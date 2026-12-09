import BorsukSevenThinAmplitude
import BorsukSevenThinTwoWidths
open scoped BigOperators RealInnerProductSpace
namespace OSP.Borsuk.ThinCertificate
open BorsukSevenWidthSimplex (centeredEnergy)

set_option maxHeartbeats 900000

theorem seven_thin_leaf_width {g : ScalarGate} {box : QPBox} {cert : QPLeaf}
    {r u k : ℝ} {p : Fin 7 → Fin 7 → ℝ} {w c : Fin 7 → ℝ} {x : Fin 7 → ℝ}
    {d s : Fin 6 → ℝ} {i j : Fin 7}
    (hbox : leafOK g box cert=true) (hdom : box.contains (w i) (w 0))
    (hi : i≠0) (hj : j≠0) (hij : i≠j)
    (hw : ∀ a,0<w a) (hW : ∑ a,w a=1)
    (hcent : ∀ t,∑ a,w a*p a t=0)
    (hp : ∀ a,energy (p a)=r^2) (hDist : ∀ a b,sqDistance (p a) (p b)≤1)
    (hmin : ∀ a,w i≤w a) (hsec : ∀ a,a≠i → w j≤w a)
    (hmax : ∀ a,w a≤w 0) (hsecMass : 5*w j≤1-w i-w 0)
    (hminU : w i≤1/7)
    (hL : 1-2*r^2≤(g.ell:ℝ)) (hLU : (g.ell:ℝ)≤1/2)
    (hu : 0≤u) (huU : u≤(g.U:ℝ)) (hk : 0≤k) (hkU : k≤(g.A:ℝ))
    (hs : ∀ a,0≤s a) (hd : ∀ a,0≤d a)
    (hDsum : ∑ a,w a.succ*d a=k*(1-2*r^2-w 0))
    (hSsum : ∑ a,w a.succ*s a=(1-w 0)*u+k*(1-2*r^2-w 0))
    (hc : x=fun t=>∑ a,c a*p a t)
    (hprofile : ∀ a,coordinatesDot x (p a)=Fin.cases 0 (fun l=>-u+s l-d l) a) :
    energy x<(g.target:ℝ) := by
  classical
  let ell := 1-2*r^2
  let D (a b : Fin 7) := if a=b then 0 else 1-sqDistance (p a) (p b)
  have hdG (a b : Fin 7) : 0≤D a b := by
    by_cases h:a=b
    · simp [D,h]
    · simpa [D,h] using sub_nonneg.mpr (hDist a b)
  have hdiag (a : Fin 7) : D a a=0 := by simp [D]
  have hsym (a b : Fin 7) : D a b=D b a := by
    by_cases h:a=b
    · subst b; rfl
    have hh : sqDistance (p a) (p b)=sqDistance (p b) (p a) := by
      unfold sqDistance
      exact Finset.sum_congr rfl fun _ _=>by ring
    simp [D,h,Ne.symm h,hh]
  have hwrows : ∀ a,w a+(∑ b,D a b*w b)=ell := seven_contact_weight_rows hW hcent hp
  have hrow (a : Fin 7) : (∑ b,D a b*w b)=ell-w a := by linarith only [hwrows a]
  have hwL (a : Fin 7) : w a≤ell := by
    have hh := Finset.sum_nonneg (s:=Finset.univ) (f:=fun b=>D a b*w b) (fun b _=>mul_nonneg (hdG a b) (hw b).le)
    linarith only [hwrows a,hh]
  have hpA := pole_lower_of_min (i:=i) hW hmax
  have hpL := pLower_cast_le hdom hpA
  have hell : 1/7≤ell := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (f:=w) (g:=fun _=>ell) (fun a _=>hwL a)
    simp only [hW,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    linarith only [hh]
  have hsimp := seven_thin_second_weight hij hW hmax
  have hQ := seven_thin_incident_quadratic hi hj hij (fun a=>(hw a).le) hW hdG hdiag hsym hwrows
  have facts := acceptRoot_facts (leaf_valid_branch hbox hdom hL (hwL i) hminU hpA
    (hmin j) (hwL j) hell hsimp hsecMass hQ)
  have hv2 : (cert.q2:ℝ)≤w j :=
    qLower_transfer facts.q2ok hdom hL (hwL i) hminU hpA facts.p0 facts.M0
      (hmin j) hsimp hsecMass hQ
  let v : ℝ := cert.q2
  let q := w i
  let U := (ell/q-1)*(ell/v-1)
  let tau := Real.sqrt U
  have hvPos : 0<v := facts.vpos
  have hvL : v≤ell := hv2.trans (hwL j)
  have hSpec := spectral_box (by linarith only [hell] : 0≤ell) hL facts.qpos hdom.1
    (hwL i) hvPos hvL facts.tau0 facts.tau1 facts.prod
  have hU0 : 0≤U := hSpec.1
  have hU1 : U<1 := hSpec.2.1
  have hTau : tau≤(cert.tau:ℝ) := hSpec.2.2
  have ht1 : tau<1 := hTau.trans_lt facts.tau1
  let f (a : Fin 7) := ell/(w a)-1
  have hf0 (a : Fin 7) : 0≤f a :=
    sub_nonneg.mpr ((le_div_iff₀ (hw a)).2 (by simpa using hwL a))
  have hfa (a : Fin 7) : f a≤ell/q-1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left (by linarith only [hell]) (hw i) (hmin a)) _
  have hfb (a : Fin 7) (ha : a≠i) : f a≤ell/v-1 :=
    sub_le_sub_right (div_le_div_of_nonneg_left (by linarith only [hell]) hvPos (hv2.trans (hsec a ha))) _
  have hprod (a b : Fin 7) (hab : a≠b) : f a*f b≤U := by
    by_cases ha:a=i
    · have hb:b≠i := fun e=>hab (ha.trans e.symm)
      exact mul_le_mul (hfa a) (hfb b hb) (hf0 b) ((hf0 a).trans (hfa a))
    · rw [mul_comm (f a)]
      exact mul_le_mul (hfa b) (hfb a ha) (hf0 a) ((hf0 b).trans (hfa b))
  have hfrow (a : Fin 7) : (∑ b,D a b*w b)=f a*w a := by
    rw [hrow]
    unfold f
    field_simp [(hw a).ne']
  have hG := contactLinear_norm_bound hw hdG hsym hdiag hU0 hf0 hfrow hprod
  have hg (a b : Fin 7) : 2*coordinatesDot (p a) (p b)=2*r^2-1+(if a=b then 1 else 0)+D a b := by
    have H := sqDistance_split (p a) (p b)
    rw [hp,hp] at H
    by_cases h:a=b
    · subst b
      have hz : sqDistance (p a) (p a)=0 := by simp [sqDistance]
      simp only [D,if_true,hz,add_zero] at *
      linarith only [H]
    · simp only [D,h,if_false,add_zero]
      linarith only [H]
  let W := k*(ell-w 0)
  let S := (1-w 0)*u+W
  have hw0 : 0≤W := mul_nonneg hk (sub_nonneg.mpr (hwL 0))
  have hS0 : 0≤S := by
    have hh : 0≤1-w 0 := by linarith only [hwL 0,hL,hLU]
    exact add_nonneg (mul_nonneg hh hu) hw0
  apply seven_thin_lifted_vertex_bound p w D hw hW hrow hsym hG ht1 (by linarith only [hell])
    hg hs hd (show _=S from hSsum) (show _=W from hDsum) (show S=(1-w 0)*u+W from rfl) hc hprofile
  intro a b coeff hcoeff hdot
  let y : Fin 7 → ℝ := fun t=>∑ l,coeff l*p l t
  have hInv := projected_width_inverse_two_rows hw hdG hsym hdiag hU0 hU1 hf0 hfrow hprod hg hcoeff
  have hCen := projected_width_two_rows hw hdG hsym hdiag hU0 hU1 hf0 hfrow hprod hg hcoeff
    ((∑ j,coordinatesDot y (p j))/7)
  change (1-tau)*energy y≤2*centeredEnergy (fun l=>coordinatesDot y (p l)) at hCen
  let z := thinProfile u (S/w a.succ) (W/w b.succ) a b
  have hProf : ∀ l,coordinatesDot y (p l)=z l := by
    intro l
    rw [hdot]
    unfold z thinProfile seven_thin_vertex
    congr 1
    funext t
    simp only [Fin.ext_iff]
  simp_rw [hProf] at hCen
  have hInv' : energy y≤2*((1+tau^2/(1-tau))*energy z-∑ a,∑ b,D a b*(z a*z b)) := by
    dsimp only at hInv
    simp_rw [show ∀ l,coordinatesDot (fun k=>∑ j,coeff j*p j k) (p l)=z l from hProf] at hInv
    simpa only [tau,Real.sq_sqrt hU0] using hInv
  by_cases hab : a=b
  · subst b
    have hsh : S/w a.succ-W/w a.succ=(1-w 0)*u/w a.succ := by unfold S; ring
    have amp := thin_amplitude_bounds (v:=(box.ql:ℝ)) (v':=(box.ql:ℝ)) hL hpL (hwL 0)
      (by linarith only [hLU] : (g.ell:ℝ)≤1) hu hk hkU facts.qpos facts.qpos
      (hdom.1.trans (hmin a.succ)) (hdom.1.trans (hmin a.succ))
    apply thin_same_vertex_sound a facts.same hTau facts.tau1 hu huU _ _ hCen
    · rw [hsh]; exact amp.2.2.2.2.1
    · rw [hsh]; exact amp.2.2.2.2.2
  · let mode {qk qj : ℚ}
        (hqk0 : 0<(qk:ℝ)) (hqj0 : 0<(qj:ℝ)) (hqkL : (qk:ℝ)≤(g.ell:ℝ))
        (hka : (qk:ℝ)≤w a.succ) (hother : ∀ l,l≠a.succ → (qj:ℝ)≤w l)
        (hok : corners g (pLower box) qk qj cert.tau false false=true ∨
               corners g (pLower box) qk qj cert.tau false true=true) :
        energy y < (g.target:ℝ) := by
      have hqb := hother b.succ (fun e=>hab (Fin.succ_injective _ e).symm)
      have amp := thin_amplitude_bounds hL hpL (hwL 0) (by linarith only [hLU] : (g.ell:ℝ)≤1)
        hu hk hkU hqk0 hqj0 hka hqb
      let wBig : ℚ := g.A*(g.ell-pLower box)
      have hbig : 0≤(wBig:ℝ) := by
        push_cast [wBig]
        exact mul_nonneg facts.A0 (sub_nonneg.mpr facts.pL)
      have hbV : 0≤((wBig/qk:ℚ):ℝ) := by push_cast; positivity
      have hdU' : W/w b.succ≤((wBig/qj:ℚ):ℝ) := by
        push_cast [wBig]
        exact amp.2.2.1
      have hsU' : S/w a.succ≤((1-(pLower box:ℝ))*u+(wBig:ℝ))/(qk:ℝ) := by
        push_cast [wBig]
        exact amp.2.2.2.1
      have hSd : 0≤S/w a.succ := div_nonneg hS0 (hw _).le
      have hDd : 0≤W/w b.succ := div_nonneg hw0 (hw _).le
      rcases hok with hC|hI
      · exact thin_distinct_center_sound a b hab hC hTau facts.tau1 hu huU hSd hsU' hDd hdU' hCen
      · have hC0 : 0≤(1:ℝ)+(cert.tau:ℝ)^2/(1-(cert.tau:ℝ)) :=
          by have h : 0<1-(cert.tau:ℝ) := sub_pos.mpr facts.tau1; positivity
        have hk1 : 1≤(((1-pLower box)/qk:ℚ):ℝ) := by
          push_cast
          apply (le_div_iff₀ hqk0).2
          linarith only [facts.pL,hqkL,hLU]
        apply thin_distinct_inverse_sound a b hab hI (Real.sqrt_nonneg U) hTau facts.tau1
          hC0 hqkL hqj0 hk1 hbV hbig hu huU hSd hsU' hDd hdU' hInv'
        apply profile_mixed_bound a b hab hdG hdiag hsym (fun l=>(hw l).le) (hrow a.succ) hL hka hqj0 hother hu hDd hbig
        push_cast at hdU'
        exact hdU'
    by_cases hpos : a.succ=i
    · exact mode facts.qpos facts.vpos facts.qL (hdom.1.trans (hmin _))
        (fun l hl=>hv2.trans (hsec l (fun e=>hl (e.trans hpos.symm)))) facts.posMin
    · exact mode facts.vpos facts.qpos facts.vL (hv2.trans (hsec _ hpos))
        (fun l _=>hdom.1.trans (hmin l)) facts.posOther

#print axioms seven_thin_leaf_width
end OSP.Borsuk.ThinCertificate
