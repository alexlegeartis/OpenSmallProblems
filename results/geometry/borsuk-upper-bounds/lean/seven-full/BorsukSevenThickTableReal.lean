import BorsukSevenThickTable
import BorsukSevenThickPole
open scoped Real
namespace OSP.Borsuk.ThickCertificate

theorem ok_of_mem {x : ThickBox} (hx : x∈boxes) : ok x=true :=
  List.all_eq_true.mp finite_check x hx

theorem box_final_bound {x : ThickBox} (hx : x∈boxes)
    {V D : ℝ} (hV : 0≤V) (hD : 0≤D)
    (h₁ : V≤(x.U:ℝ)-x.T)
    (h₂ : D≤(x.ctrl:ℝ)*(x.ell-x.pLo)*x.y+x.delta*x.diam) :
    V^2+D^2≤99999/100000 := by
  have hk := ok_of_mem hx
  unfold ok at hk
  obtain ⟨_,_,_,_,ht,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h24,h25,h26⟩ := of_decide_eq_true hk
  have hhor : (x.ctrl:ℝ)*(x.ell-x.pLo)*x.y+x.delta*x.diam≤x.hor := by exact_mod_cast h24
  have hsum : ((x.U:ℝ)-x.T)^2+(x.hor:ℝ)^2≤x.q := by exact_mod_cast h25
  have hq₀ : (x.q:ℝ)≤((99999/100000:Rat):ℝ) := Rat.cast_le.mpr h26
  have hq : (x.q:ℝ)≤99999/100000 := by norm_num at hq₀; exact hq₀
  have hs₁ := (sq_le_sq₀ hV (hV.trans h₁)).2 h₁
  have hh := h₂.trans hhor
  have hs₂ := (sq_le_sq₀ hD (hD.trans hh)).2 hh
  linarith only [hs₁,hs₂,hsum,hq]

end OSP.Borsuk.ThickCertificate
