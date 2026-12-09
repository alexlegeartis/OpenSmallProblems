import BorsukSevenThinLeafAssemble
open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

theorem seven_thin_gate_width {g : ScalarGate} {box : QPBox} {tree : QPProof QPLeaf}
    {r u k : ℝ} {p : Fin 7 → Fin 7 → ℝ} {w c : Fin 7 → ℝ} {x : Fin 7 → ℝ}
    {d s : Fin 6 → ℝ}
    (hcheck : tree.check (leafOK g) box=true)
    (hbox : ∀ i,(∀ j,w i≤w j) → box.contains (w i) (w 0))
    (hw : ∀ a,0<w a) (hW : ∑ a,w a=1)
    (hcent : ∀ t,∑ a,w a*p a t=0)
    (hp : ∀ a,energy (p a)=r^2) (hDist : ∀ a b,sqDistance (p a) (p b)≤1)
    (hmax : ∀ a,w a≤w 0)
    (hL : 1-2*r^2≤(g.ell:ℝ)) (hLU : (g.ell:ℝ)≤1/2)
    (hu : 0≤u) (huU : u≤(g.U:ℝ)) (hk : 0≤k) (hkU : k≤(g.A:ℝ))
    (hs : ∀ a,0≤s a) (hd : ∀ a,0≤d a)
    (hDsum : ∑ a,w a.succ*d a=k*(1-2*r^2-w 0))
    (hSsum : ∑ a,w a.succ*s a=(1-w 0)*u+k*(1-2*r^2-w 0))
    (hc : x=fun t=>∑ a,c a*p a t)
    (hprofile : ∀ a,coordinatesDot x (p a)=Fin.cases 0 (fun l=>-u+s l-d l) a) :
    energy x<(g.target:ℝ) := by
  obtain ⟨i,j,hi,hj,hij,hmin,hsec,hmass,hminU,_⟩ := seven_thin_weight_order hW hmax
  let H (q v : ℝ) : Prop := q=w i → v=w 0 → energy x<(g.target:ℝ)
  have hleaf {B A} (ha : leafOK g B A=true) {q v : ℝ} (hB : B.contains q v) : H q v := by
    intro hq hv
    subst q
    subst v
    exact seven_thin_leaf_width ha hB hi hj hij hw hW hcent hp hDist hmin hsec hmax hmass hminU
      hL hLU hu huU hk hkU hs hd hDsum hSsum hc hprofile
  exact QPProof.sound (Goal:=H) hleaf hcheck (hbox i hmin) rfl rfl

#print axioms seven_thin_gate_width
end OSP.Borsuk.ThinCertificate

open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

theorem thin_root_box {g : ScalarGate} {box : QPBox}
    {ell q p : ℝ} (he : 1/7≤ell) (hL : ell≤(g.ell:ℝ)) (hQu : q≤1/7)
    (hQ : 0≤q) (hP : 1/7≤p) (hPu : p≤ell)
    (hmin : ell*(1-6*ell)≤q^2)
    (hlo : (box.ql:ℝ)≤0 ∨
      (0≤(box.ql:ℝ) ∧ (box.ql:ℝ)^2≤(g.ell:ℝ)*(1-6*(g.ell:ℝ))))
    (hhi : 1/7≤(box.qh:ℝ)) (hpl : (box.pl:ℝ)≤1/7) (hph : (g.ell:ℝ)≤box.ph) :
    box.contains q p := by
  refine ⟨?_,hQu.trans hhi,hpl.trans hP,hPu.trans (hL.trans hph)⟩
  rcases hlo with h|⟨h,h2⟩
  · exact h.trans hQ
  · have hm := mul_nonneg (sub_nonneg.mpr hL)
      (show 0≤6*((g.ell:ℝ)+ell)-1 by linarith only [he,hL])
    apply (sq_le_sq₀ h hQ).1
    nlinarith only [hm,h2,hmin]

#print axioms thin_root_box
end OSP.Borsuk.ThinCertificate

open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

def thinRootOK (g : ScalarGate) (b : QPBox) : Bool :=
  decide (g.ell≤1/2 ∧ (b.ql≤0 ∨ (0≤b.ql ∧ b.ql^2≤g.ell*(1-6*g.ell))) ∧
    1/7≤b.qh ∧ b.pl≤1/7 ∧ g.ell≤b.ph)

theorem seven_thin_gate_from_check {g : ScalarGate} {box : QPBox} {tree : QPProof QPLeaf}
    {r u k : ℝ} {p : Fin 7 → Fin 7 → ℝ} {w c : Fin 7 → ℝ} {x : Fin 7 → ℝ}
    {d s : Fin 6 → ℝ}
    (hcheck : tree.check (leafOK g) box=true) (hroot : thinRootOK g box=true)
    (hw : ∀ a,0<w a) (hW : ∑ a,w a=1)
    (hcent : ∀ t,∑ a,w a*p a t=0)
    (hp : ∀ a,energy (p a)=r^2) (hDist : ∀ a b,sqDistance (p a) (p b)≤1)
    (hmax : ∀ a,w a≤w 0)
    (hL : 1-2*r^2≤(g.ell:ℝ))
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
  have hwL (a : Fin 7) : w a≤ell := by
    have hh := Finset.sum_nonneg (s:=Finset.univ) (f:=fun b=>D a b*w b)
      (fun b _=>mul_nonneg (hdG a b) (hw b).le)
    linarith only [hwrows a,hh]
  have hell : 1/7≤ell := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (f:=w) (g:=fun _=>ell) (fun a _=>hwL a)
    simp only [hW,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    linarith only [hh]
  have hP : (1:ℝ)/7≤w 0 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (f:=w) (g:=fun _=>w 0) (fun a _=>hmax a)
    simp only [hW,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    linarith only [hh]
  simp only [thinRootOK,decide_eq_true_eq] at hroot
  obtain ⟨hLu,hlo,hhi,hpl,hph⟩ := hroot
  have hLU : (g.ell:ℝ)≤1/2 := by
    have hh : (g.ell:ℝ)≤((1/2:ℚ):ℝ) := by exact_mod_cast hLu
    push_cast at hh
    exact hh
  refine seven_thin_gate_width hcheck (fun i hmin=>?_) hw hW hcent hp hDist hmax hL hLU
    hu huU hk hkU hs hd hDsum hSsum hc hprofile
  have hqU : w i≤1/7 := by
    have hh := Finset.sum_le_sum (s:=Finset.univ) (f:=fun _=>w i) (g:=w) (fun a _=>hmin a)
    simp only [hW,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at hh
    linarith only [hh]
  refine thin_root_box hell hL hqU (hw i).le hP (hwL 0)
    (seven_contact_min_weight (fun a=>(hw a).le) hW hmin hdG hdiag hsym hwrows) ?_ ?_ ?_ ?_
  · rcases hlo with h|⟨h,h'⟩
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr ⟨by exact_mod_cast h,by exact_mod_cast h'⟩
  · have H : ((1/7:ℚ):ℝ)≤(box.qh:ℝ) := by exact_mod_cast hhi
    push_cast at H
    exact H
  · have H : (box.pl:ℝ)≤((1/7:ℚ):ℝ) := by exact_mod_cast hpl
    push_cast at H
    exact H
  · exact_mod_cast hph

#print axioms seven_thin_gate_from_check
end OSP.Borsuk.ThinCertificate
