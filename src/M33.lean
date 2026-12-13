import M32

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem num_frame (X:α→L4) (P:Fin 4→α) (x:L4) :
    num X P ((frame X P).mulVec x)=vol X P • x:=by
  rw[num,cramer_eq_adjugate_mulVec,mulVec_mulVec,adjugate_mul,smul_mulVec,one_mulVec];rfl

theorem num_vertex (X:α→L4) (P:Fin 4→α) (i j:Fin 4) :
    num X P (X (P j)) i=if i=j then vol X P else 0 := by
  have h:(frame X P).mulVec (Pi.single j (1:ℤ))=X (P j):=by
    ext l; simp [mulVec,dotProduct,Pi.single_apply,frame]
  rw [←h,num_frame];simp [Pi.single_apply]
 
theorem expansion (X:α→L4) (P:Fin 4→α) (x:L4) :
    ∑i,num X P x i • X (P i)=vol X P • x:=by
  rw [vol,←mulVec_cramer]
  ext i; simp [num,mulVec,dotProduct,Finset.sum_apply,frame,mul_comm]

theorem Peak.mass (H:Peak X P) (x:L4) : ∑ i,num X P x i=vol X P*x 0:=by
  simpa [Finset.sum_apply,H.ht] using congrFun (expansion X P x) 0

theorem Peak.points (H:Peak X P) : Function.Injective (X ∘ P):=by
  intro i j e
  by_contra he
  have h:num X P (X (P i)) i=num X P (X (P j)) i:=congrArg (fun x=>num X P x i) e
  simp only [num_vertex,if_neg he] at h
  exact H.pos.ne' h

end Oda.Concrete.White

