import BorsukSevenThinVertexSound
open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

theorem pLower_cast_le {b : QPBox} {p q : ℝ}
    (hb : b.contains q p) (hp : (1-q)/6≤p) : (pLower b:ℝ)≤p := by
  unfold pLower
  push_cast
  exact max_le hb.2.2.1 (by linarith only [hb.2.1,hp])

theorem qLower_transfer {g : ScalarGate} {b : QPBox} {v : ℚ}
    {ell q p x : ℝ} (h : qLowerOK g b v=true)
    (hb : b.contains q p) (hL : ell≤(g.ell:ℝ)) (hql : q≤ell) (hq : q≤1/7)
    (hp : (1-q)/6≤p) (hpl0 : 0≤(pLower b:ℝ)) (hM : 0≤(remainingMass b:ℝ))
    (hxq : q≤x) (hsimple : 1-q-5*p≤x)
    (hx : 5*x≤1-q-p) (hQ : x^2+(1-q-p-x)^2/4≤ell*(1-2*q)+q^2-p^2) :
    (v:ℝ)≤x := by
  have hpl := pLower_cast_le hb hp
  unfold qLowerOK at h
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with (h|h)|⟨h1,h2⟩
  · exact (show (v:ℝ)≤(b.ql:ℝ) by exact_mod_cast h).trans (hb.1.trans hxq)
  · have hi : (v:ℝ)≤1-(b.qh:ℝ)-5*(b.ph:ℝ) := by exact_mod_cast h
    linarith only [hi,hb.2.1,hb.2.2.2,hsimple]
  · have hmr : 0≤1-(b.qh:ℝ)-(b.ph:ℝ) := by simpa [remainingMass,Rat.cast_sub] using hM
    have hcap := (seven_thin_incident_box hL hb.1 hb.2.1 hpl0 hpl hb.2.2.2 hql
      (by linarith only [hq] : q≤1/2) hmr).2
    have hu' : 5*(ell*(1-2*q)+q^2-p^2)-(1-q-p)^2≤
        5*(incidentCap g b:ℝ)-(remainingMass b:ℝ)^2 := by
      simpa [incidentCap,remainingMass,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using hcap
    exact seven_thin_box_second
      (show (remainingMass b:ℝ)≤1-q-p by
        simp only [remainingMass,Rat.cast_sub,Rat.cast_one]; linarith only [hb.2.1,hb.2.2.2])
      hu' hx hQ (by exact_mod_cast h1) (by exact_mod_cast h2)

theorem leaf_valid_branch {g : ScalarGate} {b : QPBox} {a : QPLeaf}
    {ell q p x : ℝ} (h : leafOK g b a=true)
    (hb : b.contains q p) (hL : ell≤(g.ell:ℝ)) (hql : q≤ell) (hq : q≤1/7)
    (hp : (1-q)/6≤p) (hxq : q≤x) (hxe : x≤ell)
    (hell : 1/7≤ell)
    (hsimple : 1-q-5*p≤x)
    (hx : 5*x≤1-q-p) (hQ : x^2+(1-q-p-x)^2/4≤ell*(1-2*q)+q^2-p^2) :
    acceptRoot g b a=true := by
  unfold leafOK at h
  have hpl := pLower_cast_le hb hp
  rcases a with ⟨n,v,tau⟩
  match n with
  | 0 =>
    simp only [decide_eq_true_eq] at h
    rcases h with hi|hi
    · have hr : (b.qh:ℝ)<(b.ql:ℝ) := by exact_mod_cast hi
      exfalso; linarith only [hb.1,hb.2.1,hr]
    · have hr : (b.ph:ℝ)<(pLower b:ℝ) := by exact_mod_cast hi
      exfalso; linarith only [hpl,hb.2.2.2,hr]
  | 1 =>
    simp only [decide_eq_true_eq] at h
    have hmr : 0≤1-(b.qh:ℝ)-(b.ph:ℝ) := by
      have hr : 0≤(remainingMass b:ℝ) := by exact_mod_cast h.1
      simpa [remainingMass,Rat.cast_sub] using hr
    have hpl0 : 0≤(pLower b:ℝ) := by exact_mod_cast h.2.1
    have hcap := (seven_thin_incident_box hL hb.1 hb.2.1 hpl0 hpl hb.2.2.2 hql
      (by linarith only [hq] : q≤1/2) hmr).2
    have HH : 5*(incidentCap g b:ℝ)<(remainingMass b:ℝ)^2 := by exact_mod_cast h.2.2
    have HHR : 5*((g.ell:ℝ)*(1-2*(b.ql:ℝ))+(b.ql:ℝ)^2-(pLower b:ℝ)^2)
        < (1-(b.qh:ℝ)-(b.ph:ℝ))^2 := by
      simpa [incidentCap,remainingMass,Rat.cast_sub,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using HH
    have hh := (seven_thin_second_from_incident hx hQ).1
    exfalso; linarith only [hcap,HHR,hh]
  | 2 =>
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have hpl0 : 0≤(pLower b:ℝ) := by exact_mod_cast h.1.2.2
    have hMr : 0≤(remainingMass b:ℝ) := by exact_mod_cast h.1.2.1
    have hv := qLower_transfer h.2 hb hL hql hq hp hpl0 hMr hxq hsimple hx hQ
    have hh : (g.ell:ℝ)<(v:ℝ) := by exact_mod_cast h.1.1
    exfalso; linarith only [hv,hL,hxe,hh]
  | 3 => exact h
  | 4 =>
    simp only [decide_eq_true_eq] at h
    have hh : (g.ell:ℝ)<1/7 := by
      have hz : (g.ell:ℝ)<((1/7:ℚ):ℝ) := by exact_mod_cast h
      push_cast at hz
      exact hz
    exfalso; linarith only [hL,hell,hh]
  | _+5 => simp at h

#print axioms qLower_transfer
#print axioms leaf_valid_branch
end OSP.Borsuk.ThinCertificate

namespace OSP.Borsuk.ThinCertificate

theorem spectral_box {ell L q ql v tau : ℝ}
    (he : 0≤ell) (hL : ell≤L) (hq0 : 0<ql) (hq : ql≤q) (hqe : q≤ell)
    (hv : 0<v) (hve : v≤ell) (ht : 0≤tau) (ht' : tau<1)
    (hprod : (L/ql-1)*(L/v-1)≤tau^2) :
    let U := (ell/q-1)*(ell/v-1)
    0≤U ∧ U<1 ∧ Real.sqrt U≤tau := by
  have hqP := hq0.trans_le hq
  have ha : 0≤ell/q-1 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hqP).2 (by simpa using hqe)
  have hb : 0≤ell/v-1 := by
    apply sub_nonneg.mpr
    exact (le_div_iff₀ hv).2 (by simpa using hve)
  have ha' : ell/q-1≤L/ql-1 := sub_le_sub_right (div_le_div₀ (he.trans hL) hL hq0 hq) _
  have hb' : ell/v-1≤L/v-1 :=
    sub_le_sub_right (div_le_div_of_nonneg_right hL hv.le) _
  let U := (ell/q-1)*(ell/v-1)
  have hU0 : 0≤U := mul_nonneg ha hb
  have hUp : U≤tau^2 := (mul_le_mul ha' hb' hb (ha.trans ha')).trans hprod
  refine ⟨hU0,?_,?_⟩
  · have h1 := (sq_lt_sq₀ ht (by norm_num : (0:ℝ)≤1)).2 ht'
    linarith only [hUp,h1]
  · apply (sq_le_sq₀ (Real.sqrt_nonneg U) ht).1
    rwa [Real.sq_sqrt hU0]

#print axioms spectral_box
end OSP.Borsuk.ThinCertificate

open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

structure LeafFacts (g : ScalarGate) (b : QPBox) (a : QPLeaf) : Prop where
  qpos : (0:ℝ)<b.ql
  vpos : (0:ℝ)<a.q2
  tau0 : (0:ℝ)≤a.tau
  tau1 : (a.tau:ℝ)<1
  qL : (b.ql:ℝ)≤g.ell
  vL : (a.q2:ℝ)≤g.ell
  L0 : (0:ℝ)≤g.ell
  U0 : (0:ℝ)≤g.U
  A0 : (0:ℝ)≤g.A
  T0 : (0:ℝ)<g.target
  p0 : (0:ℝ)≤pLower b
  pL : (pLower b:ℝ)≤g.ell
  M0 : (0:ℝ)≤remainingMass b
  prod : ((g.ell:ℝ)/b.ql-1)*((g.ell:ℝ)/a.q2-1)≤(a.tau:ℝ)^2
  q2ok : qLowerOK g b a.q2=true
  same : corners g (pLower b) b.ql b.ql a.tau true false=true
  posMin : corners g (pLower b) b.ql a.q2 a.tau false false=true ∨
    corners g (pLower b) b.ql a.q2 a.tau false true=true
  posOther : corners g (pLower b) a.q2 b.ql a.tau false false=true ∨
    corners g (pLower b) a.q2 b.ql a.tau false true=true

theorem acceptRoot_facts {g : ScalarGate} {b : QPBox} {a : QPLeaf}
    (h : acceptRoot g b a=true) : LeafFacts g b a := by
  simp only [acceptRoot,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨B,hv⟩,hSame⟩,hPos⟩,hOther⟩ := h
  obtain ⟨p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11,p12,p13,p14⟩ := B
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,hv,hSame,hPos,hOther⟩ <;> exact_mod_cast (by assumption)

theorem pole_lower_of_min {w : Fin 7 → ℝ} {i : Fin 7}
    (hW : ∑ j,w j=1) (hp : ∀ j,w j≤w 0) :
    (1-w i)/6≤w 0 := by
  have hi := Finset.sum_erase_add Finset.univ w (Finset.mem_univ i)
  rw [hW] at hi
  have hh := Finset.sum_le_sum (s:=Finset.univ.erase i) (f:=w) (g:=fun _=>w 0)
    (fun j _=>hp j)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ i),
    Finset.card_univ,Fintype.card_fin] at hh
  norm_num at hh
  linarith only [hi,hh,hW]

#print axioms acceptRoot_facts
#print axioms pole_lower_of_min
end OSP.Borsuk.ThinCertificate
