import PachOrientation
namespace OSP.Pach
open Real Set
noncomputable section

theorem physical_arc_width (p : Plane) (hp : p.1^2+p.2^2<1)
    (c C a A b B : ℝ) (hc : c≤C) (ha : a≤A) (hb : b≤B)
    (hCA : liftRay p C<liftRay p a) (hAB : liftRay p A<liftRay p b)
    (hBC : liftRay p B<liftRay p c+2*π)
    (hCA' : liftRay p A-liftRay p c<π) (hAB' : liftRay p B-liftRay p a<π)
    (hBC' : liftRay p C+2*π-liftRay p b<π) :
    C-c≤π/3 ∨ A-a≤π/3 ∨ B-b≤π/3 := by
  have hmono := liftRay_strictMono p hp
  have hmono' := hmono.monotone
  have hcA : C<a := hmono.lt_iff_lt.mp hCA
  have haB : A<b := hmono.lt_iff_lt.mp hAB
  have hbC : B<c+2*π := hmono.lt_iff_lt.mp (by rw [liftRay_period]; exact hBC)
  refine cyclic_arc_box_short c a b (C-c) (A-a) (B-b) p
    (by linarith) (by linarith) (by linarith) ?_
  intro i hi j hj k hk
  have hi' : liftRay p c≤liftRay p i ∧ liftRay p i≤liftRay p C :=
    ⟨hmono' hi.1,hmono' (by linarith [hi.2])⟩
  have hj' : liftRay p a≤liftRay p j ∧ liftRay p j≤liftRay p A :=
    ⟨hmono' hj.1,hmono' (by linarith [hj.2])⟩
  have hk' : liftRay p b≤liftRay p k ∧ liftRay p k≤liftRay p B :=
    ⟨hmono' hk.1,hmono' (by linarith [hk.2])⟩
  exact strictPin_closedPin (strict_center_to_pin p hp i j k
    (strict_center_angular (by linarith [hi'.2,hj'.1]) (by linarith [hj'.2,hk'.1])
      (by linarith [hk'.2,hi'.1]) (by linarith [hj'.2,hi'.1]) (by linarith [hk'.2,hj'.1])
      (by linarith [hi'.2,hk'.1])))

#print axioms physical_arc_width
end
end OSP.Pach
