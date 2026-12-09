import BorsukSevenThinRectSelect
import BorsukSevenThinCert0
namespace OSP.Borsuk.ThinCertificate
set_option maxRecDepth 4096
set_option maxHeartbeats 0
theorem rect_link_0 (h : Fin 4) (t : Fin 5) :
    ∃ tree : QPProof QPLeaf, tree.check (leafOK (rectAt 0 h t).gate) (rectAt 0 h t).box=true := by
  fin_cases h <;> fin_cases t
  · exact ⟨Band0.t0,Band0.ok0⟩
  · exact ⟨Band0.t1,Band0.ok1⟩
  · exact ⟨Band0.t2,Band0.ok2⟩
  · exact ⟨Band0.t3,Band0.ok3⟩
  · exact ⟨Band0.t4,Band0.ok4⟩
  · exact ⟨Band0.t5,Band0.ok5⟩
  · exact ⟨Band0.t6,Band0.ok6⟩
  · exact ⟨Band0.t7,Band0.ok7⟩
  · exact ⟨Band0.t8,Band0.ok8⟩
  · exact ⟨Band0.t9,Band0.ok9⟩
  · exact ⟨Band0.t10,Band0.ok10⟩
  · exact ⟨Band0.t11,Band0.ok11⟩
  · exact ⟨Band0.t12,Band0.ok12⟩
  · exact ⟨Band0.t13,Band0.ok13⟩
  · exact ⟨Band0.t14,Band0.ok14⟩
  · exact ⟨Band0.t15,Band0.ok15⟩
  · exact ⟨Band0.t16,Band0.ok16⟩
  · exact ⟨Band0.t17,Band0.ok17⟩
  · exact ⟨Band0.t18,Band0.ok18⟩
  · exact ⟨Band0.t19,Band0.ok19⟩
#print axioms rect_link_0
end OSP.Borsuk.ThinCertificate
