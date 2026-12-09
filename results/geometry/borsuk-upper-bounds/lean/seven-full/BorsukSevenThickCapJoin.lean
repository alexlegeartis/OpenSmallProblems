import BorsukSevenThickSelector
open scoped RealInnerProductSpace
namespace OSP.Borsuk

theorem seven_thick_high_join {e x z : E7} (he : ‖e‖=1) {r R T U S D : ℝ}
    (hR : r≤R) (hr : 0≤r) (hT : 0≤T) (hU : 0≤U)
    (hx : T≤⟪e,x⟫) (hz : U≤⟪e,z⟫) (hxn : ‖x‖≤r) (hzn : ‖z‖≤r)
    (hS : 0≤S) (hD : 0≤D) (hST : R^2-T^2≤S^2) (hDU : R^2-U^2≤D^2)
    (hC : 2*R^2-2*T*U+2*S*D≤99999/100000) : ‖x-z‖^2≤99999/100000 := by
  let s := ‖radialHorizontal e x‖
  let t := ‖radialHorizontal e z‖
  have hs0 : 0≤s := norm_nonneg _
  have ht0 : 0≤t := norm_nonneg _
  have hrx := (sq_le_sq₀ (norm_nonneg _) hr).2 hxn
  have hrz := (sq_le_sq₀ (norm_nonneg _) hr).2 hzn
  have hrr := (sq_le_sq₀ hr (hr.trans hR)).2 hR
  have hxT := (sq_le_sq₀ hT (hT.trans hx)).2 hx
  have hzU := (sq_le_sq₀ hU (hU.trans hz)).2 hz
  have hsEq : s^2+⟪e,x⟫^2=‖x‖^2 := radial_horizontal_norm_sq he
  have htEq : t^2+⟪e,z⟫^2=‖z‖^2 := radial_horizontal_norm_sq he
  have hs : s≤S := (sq_le_sq₀ hs0 hS).mp (by linarith only [hsEq,hrx,hrr,hxT,hST])
  have ht : t≤D := (sq_le_sq₀ ht0 hD).mp (by linarith only [htEq,hrz,hrr,hzU,hDU])
  have hdiff : ‖radialHorizontal e x-radialHorizontal e z‖≤s+t := norm_sub_le _ _
  have hdsq := (sq_le_sq₀ (norm_nonneg _) (add_nonneg hs0 ht0)).2 hdiff
  have hdist := middle_cap_pair_from_bounds hR hr hT hU hx hz hs0 ht0 hs ht hrx hrz hC
  rw [radial_horizontal_dist he]
  nlinarith only [hsEq,htEq,hdsq,hdist]
#print axioms seven_thick_high_join
end OSP.Borsuk
