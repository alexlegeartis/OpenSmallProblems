import BorsukSevenThinLeafSound
open scoped BigOperators
namespace OSP.Borsuk.ThinCertificate

theorem thin_amplitude_bounds {ell L p pl u A a wi wj v v' : ℝ}
    (hell : ell≤L) (hp : pl≤p) (hp' : p≤ell) (hL : L≤1)
    (hu : 0≤u) (ha : 0≤a) (hA : a≤A)
    (hv : 0<v) (hv' : 0<v') (hvi : v≤wi) (hvj : v'≤wj) :
    let W := a*(ell-p)
    let S := (1-p)*u+W
    let bigW := A*(L-pl)
    0≤W ∧ 0≤S ∧ W/wj≤bigW/v' ∧
    S/wi≤((1-pl)*u+bigW)/v ∧
    0≤(1-p)*u/wi ∧ (1-p)*u/wi≤(1-pl)*u/v := by
  dsimp only
  have hW : 0≤a*(ell-p) := mul_nonneg ha (sub_nonneg.mpr hp')
  have hB : a*(ell-p)≤A*(L-pl) := by
    apply mul_le_mul hA _ (sub_nonneg.mpr hp') (ha.trans hA)
    linarith only [hell,hp]
  have hpu := mul_nonneg (show 0≤1-p by linarith only [hL,hell,hp']) hu
  have hSind : (1-p)*u+a*(ell-p)≤(1-pl)*u+A*(L-pl) :=
    add_le_add (mul_le_mul_of_nonneg_right (by linarith only [hp]) hu) hB
  exact ⟨hW,add_nonneg hpu hW,div_le_div₀ (hW.trans hB) hB hv' hvj,
    div_le_div₀ ((add_nonneg hpu hW).trans hSind) hSind hv hvi,
    div_nonneg hpu (hv.le.trans hvi),div_le_div₀ (hpu.trans
      (mul_le_mul_of_nonneg_right (by linarith only [hp]) hu))
      (mul_le_mul_of_nonneg_right (by linarith only [hp]) hu) hv hvi⟩

#print axioms thin_amplitude_bounds
end OSP.Borsuk.ThinCertificate
