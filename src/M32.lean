import M31

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem Cloud.max [Fintype α] (H: Cloud X):∃P,Peak X P:=by
  let b : Fin 4→L4:=fun j i => if i=0∨i=j then 1 else 0
  choose P hp using fun j=>H.full (b j) (by simp[b])
  refine maxFrame P ?_ H
  let f:=Int.castRingHom (ZMod 2)
  let M:= f.mapMatrix (frame X P)
  have e (i j) : M i j=if i=0 ∨ i=j then 1 else 0:=by
    change (↑(X (P j) i) : ZMod 2)=_
    have h:(↑(X (P j) i) : ZMod 2)=↑(b j i):=(ZMod.intCast_eq_intCast_iff _ _ 2).mpr
      (by simpa using hp j i)
    rw [h];simp [b]
  have hu : M.BlockTriangular id:=by
    intro i j h
    change j < i at h
    rw[e,if_neg]; omega
  have he : f (vol X P)=1:=by
    rw[vol,f.map_det]
    change M.det=1
    rw [Matrix.det_of_upperTriangular hu]
    exact Finset.prod_eq_one (by simp[e])
  intro h;rw [h,map_zero] at he;exact zero_ne_one he

theorem num_apply (X:α→L4) (P:Fin 4→α) (x:L4) (i:Fin 4) :
    num X P x i=(Matrix.of fun l r=>if r=i then x l else X (P r) l).det:=by
  rw [num,cramer_apply]
  congr 1;ext l r;rw[Matrix.updateCol_apply];rfl

theorem Peak.bound (H:Peak X P) (a:α) (i:Fin 4) :
    |num X P (X a) i|≤vol X P := by
  have he:num X P (X a) i=vol X (Function.update P i a):=by
    rw[num_apply,vol];congr 1;ext l r;by_cases hr:r=i<;>simp[frame,hr]
  rw[he]; exact H.best _

end Oda.Concrete.White

