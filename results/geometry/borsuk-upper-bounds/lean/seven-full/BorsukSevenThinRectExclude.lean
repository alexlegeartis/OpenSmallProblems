import BorsukSevenThinRectScale
import BorsukSevenThinRectBase
import BorsukSevenThinRectLink
open scoped BigOperators
open OSP.Borsuk.ThickCertificate (rowRLo rowRHi rowU rowH)
namespace OSP.Borsuk.ThinCertificate
set_option maxHeartbeats 800000

theorem seven_thin_rect_exclude (b : Fin 14)
    {r h R t v S B u : ℝ} {p : Fin 7 → Fin 7 → ℝ} {w c : Fin 7 → ℝ} {x : Fin 7 → ℝ}
    {d s : Fin 6 → ℝ}
    (hrL : (rowRLo b:ℝ)≤r) (hrH : r≤rowRHi b)
    (hR : 0<R) (h0 : 0≤h) (hH : h≤rowH b) (hRs : R^2+h^2=r^2)
    (ht : -(rowJ b:ℝ)≤t) (ht' : t≤rowC b)
    (hv0 : 0≤v) (hv1 : v≤rowU b) (hS0 : 0<S)
    (hS : 405/1000-v^2≤S^2) (hB0 : 0≤B) (hB : B^2=r^2-(1/(2*r)-r)^2)
    (hu0 : u≤(17/200)*B+1/(200000*S))
    (hw : ∀ a,0<w a) (hW : ∑ a,w a=1)
    (hcent : ∀ z,∑ a,w a*p a z=0)
    (hp : ∀ a,energy (p a)=R^2) (hDist : ∀ a b,sqDistance (p a) (p b)≤1)
    (hmax : ∀ a,w a≤w 0)
    (hs : ∀ a,0≤s a) (hd : ∀ a,0≤d a) (hc : x=fun z=>∑ a,c a*p a z)
    (hEnergy : energy x=1-t^2) :
    let e := h/(2*r*R)
    let u' := max 0 (u+e*t)
    let k' := v/(2*r*S)-e*t
    0≤k' →
    (∑ a,w a.succ*d a=k'*(1-2*R^2-w 0)) →
    (∑ a,w a.succ*s a=(1-w 0)*u'+k'*(1-2*R^2-w 0)) →
    (∀ a,coordinatesDot x (p a)=Fin.cases 0 (fun l=>-u'+s l-d l) a) →
    False := by
  dsimp only
  intro hk hDsum hSsum hprofile
  obtain ⟨i,j,hr⟩ := rect_select b h0 hH ht ht'
  obtain ⟨hu,ha⟩ := rect_base_terms b i j hrL hrH hv0 hv1 hS0 hS hB0 hB hu0
  obtain ⟨he,hU,hA,hT⟩ := rect_actual_scale b i j hrL hrH hR h0 hRs hr hu ha
  obtain ⟨tree,hcheck⟩ := rect_link b i j
  have hroot := List.all_eq_true.mp all_thin_roots _ (rect_member b i j)
  have HH := seven_thin_gate_from_check hcheck hroot hw hW hcent hp hDist hmax he
    (le_max_left _ _) hU hk hA hs hd hDsum hSsum hc hprofile
  linarith only [HH,hEnergy,hT]
#print axioms seven_thin_rect_exclude
end OSP.Borsuk.ThinCertificate
