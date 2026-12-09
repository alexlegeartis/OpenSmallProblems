import BorsukSevenThinScalarSecond
namespace OSP.Borsuk.ThinCertificate

theorem center7_cast (u s d : ℚ) : (center7 u s d:ℝ)=centerR (u:ℝ) s d := by
  unfold center7 centerR form7
  push_cast
  ring

theorem raw7_cast (u s d : ℚ) : (raw7 u s d:ℝ)=rawR (u:ℝ) s d := by
  unfold raw7 rawR
  push_cast
  ring

theorem rat_corners_grid {g : ScalarGate} {p qk qj tau : ℚ} {same second : Bool}
    (h : corners g p qk qj tau same second=true) :
    let W := if same then 0 else g.A*(g.ell-p)
    ∀ u∈([0,g.U] : List ℚ), ∀ s∈([0,((1-p)*u+W)/qk] : List ℚ), ∀ d∈([0,W/qj] : List ℚ),
      endpoint g.target tau u s d g.ell qk qj W second=true := by
  dsimp only
  intro u hu s hs d hd
  unfold corners at h
  apply List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h u hu) s hs) d hd

theorem centered_rat_corners_sound {g : ScalarGate} {p qk qj tau : ℚ} {same : Bool}
    {u s d : ℝ} (h : corners g p qk qj tau same false=true) :
    let W : ℚ := if same then 0 else g.A*(g.ell-p)
    0≤u → u≤(g.U:ℝ) →
    0≤s → s≤((1-(p:ℝ))*u+(W:ℝ))/(qk:ℝ) →
    0≤d → d≤((W/qj:ℚ):ℝ) →
    2*centerR u s d<(g.target:ℝ)*(1-(tau:ℝ)) := by
  dsimp only
  let W : ℚ := if same then 0 else g.A*(g.ell-p)
  intro hu hU hs hS hd hD
  change s≤((1-(p:ℝ))*u+(W:ℝ))/(qk:ℝ) at hS
  change d≤((W/qj:ℚ):ℝ) at hD
  have hsM : s≤((((1-p)/qk:ℚ):ℝ)*u+((W/qk:ℚ):ℝ)) := by
    push_cast
    rw [←mul_div_right_comm,←add_div]
    exact hS
  have hf : centerR u s d < (g.target:ℝ)*(1-(tau:ℝ))/2 := by
    apply centered_rect hu hU hs hsM hd hD
    intro u' hu' s' hs' d' hd'
    have huQ : ∃ v∈([0,g.U] : List ℚ), (v:ℝ)=u' := by
      rcases (by simpa using hu' : u'=0 ∨ u'=(g.U:ℝ)) with h'|h'
      · exact ⟨0,by simp,by simp [h']⟩
      · exact ⟨g.U,by simp,h'.symm⟩
    obtain ⟨v,hv,rfl⟩ := huQ
    have hrw : ((((1-p)/qk:ℚ):ℝ)*(v:ℝ)+((W/qk:ℚ):ℝ))=
        ((((1-p)*v+W)/qk:ℚ):ℝ) := by
      push_cast
      rw [←mul_div_right_comm,←add_div]
    rw [hrw] at hs'
    obtain ⟨w,hw,rfl⟩ : ∃ w∈([0,((1-p)*v+W)/qk] : List ℚ), (w:ℝ)=s' := by
      rcases (by simpa using hs' : s'=0 ∨ s'=((((1-p)*v+W)/qk:ℚ):ℝ)) with hz|hz
      · exact ⟨0,by simp,by simp [hz]⟩
      · exact ⟨((1-p)*v+W)/qk,by simp,hz.symm⟩
    obtain ⟨z,hz,rfl⟩ : ∃ z∈([0,W/qj] : List ℚ), (z:ℝ)=d' := by
      rcases (by simpa using hd' : d'=0 ∨ d'=((W/qj:ℚ):ℝ)) with hk|hk
      · exact ⟨0,by simp,by simp [hk]⟩
      · exact ⟨W/qj,by simp,hk.symm⟩
    have ht := rat_corners_grid h v hv w hw z hz
    simp only [endpoint,Bool.false_eq_true,if_false,decide_eq_true_eq] at ht
    have hreal : (2:ℝ)*(center7 v w z:ℝ)<(g.target:ℝ)*(1-(tau:ℝ)) := by exact_mod_cast ht
    rw [center7_cast] at hreal
    linarith only [hreal]
  linarith only [hf]

theorem second_rat_corners_sound {g : ScalarGate} {p qk qj tau : ℚ} {same : Bool}
    {u s d : ℝ} (h : corners g p qk qj tau same true=true)
    (hC : 0≤(1:ℝ)+(tau:ℝ)^2/(1-(tau:ℝ)))
    (hE : (qk:ℝ)≤(g.ell:ℝ)) (ha : 0<(qj:ℝ)) (hk : 1≤(((1-p)/qk:ℚ):ℝ)) :
    let W : ℚ := if same then 0 else g.A*(g.ell-p)
    0≤((W/qk:ℚ):ℝ) → 0≤(W:ℝ) →
    0≤u → u≤(g.U:ℝ) →
    0≤s → s≤((1-(p:ℝ))*u+(W:ℝ))/(qk:ℝ) →
    0≤d → d≤((W/qj:ℚ):ℝ) →
    secondR (2*(1+(tau:ℝ)^2/(1-(tau:ℝ)))) (4*((g.ell:ℝ)-(qk:ℝ)))
      (1/(qj:ℝ)) ((W:ℝ)/(qj:ℝ)^2) u s d < (g.target:ℝ) := by
  dsimp only
  let W : ℚ := if same then 0 else g.A*(g.ell-p)
  intro hV hW hu hU hs hS hd hD
  change 0≤((W/qk:ℚ):ℝ) at hV
  change 0≤(W:ℝ) at hW
  change s≤((1-(p:ℝ))*u+(W:ℝ))/(qk:ℝ) at hS
  change d≤((W/qj:ℚ):ℝ) at hD
  have hsM : s≤((((1-p)/qk:ℚ):ℝ)*u+((W/qk:ℚ):ℝ)) := by
    push_cast
    rw [←mul_div_right_comm,←add_div]
    exact hS
  apply second_rect hu hU hs hsM hd hD (by positivity : 0≤2*(1+(tau:ℝ)^2/(1-(tau:ℝ))))
    (by linarith only [hE]) (by positivity : 0≤1/(qj:ℝ))
    (by positivity : 0≤(W:ℝ)/(qj:ℝ)^2) hk hV
  intro u' hu' s' hs' d' hd'
  have huQ : ∃ v∈([0,g.U] : List ℚ), (v:ℝ)=u' := by
    rcases (by simpa using hu' : u'=0 ∨ u'=(g.U:ℝ)) with h'|h'
    · exact ⟨0,by simp,by simp [h']⟩
    · exact ⟨g.U,by simp,h'.symm⟩
  obtain ⟨v,hv,rfl⟩ := huQ
  have hrw : ((((1-p)/qk:ℚ):ℝ)*(v:ℝ)+((W/qk:ℚ):ℝ))=
      ((((1-p)*v+W)/qk:ℚ):ℝ) := by
    push_cast
    rw [←mul_div_right_comm,←add_div]
  rw [hrw] at hs'
  obtain ⟨w,hw,rfl⟩ : ∃ w∈([0,((1-p)*v+W)/qk] : List ℚ), (w:ℝ)=s' := by
    rcases (by simpa using hs' : s'=0 ∨ s'=((((1-p)*v+W)/qk:ℚ):ℝ)) with hz|hz
    · exact ⟨0,by simp,by simp [hz]⟩
    · exact ⟨((1-p)*v+W)/qk,by simp,hz.symm⟩
  obtain ⟨z,hz,rfl⟩ : ∃ z∈([0,W/qj] : List ℚ), (z:ℝ)=d' := by
    rcases (by simpa using hd' : d'=0 ∨ d'=((W/qj:ℚ):ℝ)) with hk|hk
    · exact ⟨0,by simp,by simp [hk]⟩
    · exact ⟨W/qj,by simp,hk.symm⟩
  have ht := rat_corners_grid h v hv w hw z hz
  simp only [endpoint,if_true,decide_eq_true_eq] at ht
  have hreal : (2:ℝ)*((1+(tau:ℝ)^2/(1-(tau:ℝ)))*(raw7 v w z:ℝ)+
      2*max ((w:ℝ)-(v:ℝ)) 0*((g.ell:ℝ)-(qk:ℝ))*((v:ℝ)/(qj:ℝ)+(W:ℝ)/(qj:ℝ)^2))<(g.target:ℝ) := by
    exact_mod_cast ht
  rw [raw7_cast] at hreal
  unfold secondR
  convert hreal using 1 <;> ring

#print axioms second_rat_corners_sound
#print axioms centered_rat_corners_sound
end OSP.Borsuk.ThinCertificate
