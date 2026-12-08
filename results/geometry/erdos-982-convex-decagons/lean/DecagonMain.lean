import DecagonBridge0
import DecagonBridge1
import DecagonRegular
open Set
namespace OSP.Decagon

theorem no_small_pins (p : Fin 10 → P) (hp : cyclicConvex p) :
    ¬ SmallSquaredPins p := by
  intro h
  obtain ⟨o,k,t,R,ball,h0,h4,hc,hull⟩ := normalizedCircumscribedCaps p hp h
  let f := rotation (fun i => subP (p i) o) k
  have htConv : cyclicConvex (fun i => subP (p i) o) := by
    refine ⟨(translateInjective o).comp hp.1,?_⟩
    intro i j l hh
    simpa only [translateTurn] using hp.2 i j l hh
  have htSmall : SmallSquaredPins (fun i => subP (p i) o) := by
    unfold SmallSquaredPins at *
    simpa only [translateDsq] using h
  have hConv := convRotate htConv k
  have hSmall := sqSmallToActual f (smallRotate htSmall k)
  cases t
  · exact geometryCase1 orderCertificate1 f hConv R ball h0 h4 hc hull hSmall
  · exact geometryCase0 orderCertificate0 f hConv R ball h0 h4 hc hull hSmall

theorem erdos982_decagon (p : Fin 10 → P) (hp : cyclicConvex p) :
    ∃ pin a b c d e : Fin 10, a≠pin ∧ b≠pin ∧ c≠pin ∧ d≠pin ∧ e≠pin ∧
      lenP (p pin) (p a) ≠ lenP (p pin) (p b) ∧
      lenP (p pin) (p a) ≠ lenP (p pin) (p c) ∧
      lenP (p pin) (p a) ≠ lenP (p pin) (p d) ∧
      lenP (p pin) (p a) ≠ lenP (p pin) (p e) ∧
      lenP (p pin) (p b) ≠ lenP (p pin) (p c) ∧
      lenP (p pin) (p b) ≠ lenP (p pin) (p d) ∧
      lenP (p pin) (p b) ≠ lenP (p pin) (p e) ∧
      lenP (p pin) (p c) ≠ lenP (p pin) (p d) ∧
      lenP (p pin) (p c) ≠ lenP (p pin) (p e) ∧
      lenP (p pin) (p d) ≠ lenP (p pin) (p e) := by
  have hbad := no_small_pins p hp
  unfold SmallSquaredPins at hbad
  push Not at hbad
  obtain ⟨pin,a,b,c,d,e,ha,hb,hc,hd,he,H0,H1,H2,H3,H4,H5,H6,H7,H8,H9⟩ := hbad
  have H (x y : Fin 10) (h : dsq (p pin) (p x) ≠ dsq (p pin) (p y)) :
      lenP (p pin) (p x) ≠ lenP (p pin) (p y) := by
    intro e
    have ee := congrArg (fun u : ℝ => u^2) e
    rw [lenPSq,lenPSq] at ee
    exact h ee
  exact ⟨pin,a,b,c,d,e,ha,hb,hc,hd,he,H _ _ H0,H _ _ H1,H _ _ H2,H _ _ H3,H _ _ H4,H _ _ H5,H _ _ H6,H _ _ H7,H _ _ H8,H _ _ H9⟩

theorem erdos982_euclidean_decagon (p : Fin 10 → Plane) (hp : cyclicConvex (coords ∘ p)) :
    ∃ pin a b c d e : Fin 10, a≠pin ∧ b≠pin ∧ c≠pin ∧ d≠pin ∧ e≠pin ∧
      dist (p pin) (p a) ≠ dist (p pin) (p b) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p c) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p a) ≠ dist (p pin) (p e) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p c) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p b) ≠ dist (p pin) (p e) ∧
      dist (p pin) (p c) ≠ dist (p pin) (p d) ∧
      dist (p pin) (p c) ≠ dist (p pin) (p e) ∧
      dist (p pin) (p d) ≠ dist (p pin) (p e) := by
  simp only [distCoord]
  exact erdos982_decagon (coords ∘ p) hp

#print axioms erdos982_euclidean_decagon
end OSP.Decagon
