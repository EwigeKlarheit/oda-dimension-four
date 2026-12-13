import M57

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem Cloud.independent (H:Cloud X) {n:L4→+ℤ} (h:IsLabel X n P)
    (e:P 0≠P 1) (f:P 1≠P 2) (g:P 0≠P 2):vol X P≠0:=by
  intro hv
  obtain ⟨w,hw,eq⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr hv
  have hem:(∑i,w i • X (P i))=0:=by
    convert eq using 1
    ext l; simp [mulVec,dotProduct,Finset.sum_apply,frame,mul_comm]
  have he (p:L4→+ℤ) : w 0*p (X (P 0))+w 1*p (X (P 1))+w 2*p (X (P 2))+w 3*p (X (P 3))=0:=by
    have t:=congrArg p hem
    simp only [map_sum,map_zsmul] at t;simpa [Fin.sum_univ_four] using t
  have wt:w 3=0:=by simpa [h 0,h 1,h 2,h 3] using he n
  have hm:w 0+w 1+w 2=0:=by
    simpa [Fin.sum_univ_four,H.ht,wt] using congrFun hem 0
  obtain ⟨w0,w1,w2⟩:=H.triangle e f g hm (fun p=>by simpa [wt] using he p)
  apply hw;ext i;fin_cases i
  · exact w0
  · exact w1
  · exact w2
  exact wt

end Oda.Concrete.White

