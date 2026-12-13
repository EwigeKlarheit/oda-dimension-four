import M53

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

structure Simplex (X:α→L4) (P:Fin 4→α) : Prop extends Cloud X where
  pos:0<vol X P

theorem Simplex.mass (H:Simplex X P) (x:L4) : ∑ i,num X P x i=vol X P*x 0:=by
  simpa [Finset.sum_apply,H.ht] using congrFun (expansion X P x) 0

theorem Simplex.points (H:Simplex X P) : Function.Injective (X ∘ P):=by
  intro i j e
  by_contra he
  have h:num X P (X (P i)) i=num X P (X (P j)) i:=congrArg (fun x=>num X P x i) e
  simp only [num_vertex,if_neg he] at h
  exact H.pos.ne' h

theorem Simplex.small (H:Simplex X P) (x:L4)
    (hl:∀i,0≤num X P x i) (hu:∀i,num X P x i<vol X P) : x 0≠1:=by
  intro he
  have hs:=H.mass x
  rw[he,mul_one] at hs
  obtain ⟨a,ha⟩:=H.sharp P (num X P x) hl he (by rw[hs,expansion])
  have e : ∃i,0<num X P x i:=by
    by_contra! t
    have hm := Finset.sum_nonpos (s:=Finset.univ) (f:=num X P x) (fun i _=>t i)
    exact H.pos.not_ge (hs ▸ hm)
  obtain ⟨i,hi⟩:=e
  have hf:(∑ j,num X P x j)=num X P x i:=by
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_
    intro j _ hji
    by_contra hn
    have e: P j=P i:=(ha _ ((hl j).lt_of_ne (Ne.symm hn))).trans (ha _ hi).symm
    exact hji (H.points (congrArg X e))
  exact (hu i).ne (hf.symm.trans hs)

end Oda.Concrete.White

