import M55

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

def IsLabel (X:α→L4) (n:L4→+ℤ) (P:Fin 4→α):=
  ∀j,n (X (P j))=if j=3 then 1 else 0

theorem indicated (p:L4→+ℤ) (X:α→L4) (P:Fin 4→α) (x:L4) :
    (∑i,num X P x i*p (X (P i)))=vol X P*p x:=by
  have e:=congrArg p (expansion X P x)
  simp only [map_sum,map_zsmul] at e
  simpa using e

theorem Simplex.raw {n:L4→+ℤ} (H:Simplex X P) (h:IsLabel X n P) : Raw X P:=by
  intro x j
  have ha:=indicated n X P x
  simp only [Fin.sum_univ_four,h 0,h 1,h 2,h 3] at ha
  have he:num X P x 3=vol X P*n x:=by simpa using ha
  exact H.same_zero (i:=3) (x:=x) ⟨n x,he⟩ j

theorem Cloud.exposed (H:Cloud X) (a:α):∃p:L4→+ℤ,∀b,b≠a→p (X b)<p (X a):=by
  obtain ⟨p,b,h,e⟩:=H.barrier _ (H.ht a)
  have : a=b:=by by_contra ne;exact h.not_gt (e _ ne)
  exact ⟨p,this.symm ▸ e⟩

end Oda.Concrete.White

