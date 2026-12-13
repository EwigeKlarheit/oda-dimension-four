import M45

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem num_replace (X:α→L4) (P:Fin 4→α) (a:α) (i:Fin 4):
    num X P (X a) i=vol X (Function.update P i a):=by
  rw[num_apply,vol];congr 1;ext l r;by_cases hr:r=i<;>simp[frame,hr]

theorem num_exchange (e:i≠j) (x:L4) (a:α) :
    let Q:=Function.update P i a
    vol X P*num X Q x j=num X P x j*vol X Q+num X P x i*num X Q (X (P i)) j:=by
  intro Q
  have hh:=congrArg (fun z=>num X Q z j) (expansion X P x)
  dsimp only at hh;rw [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
  rw [←hh,←Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  congr 1
  · rw[Finset.sum_eq_single_of_mem j (by simp[e.symm])]
    · rw [map_smul,Pi.smul_apply,smul_eq_mul,show X (P j)=X (Q j) by simp[Q,e.symm],
         num_vertex,if_pos rfl]
    intro k hk hkj
    rw [map_smul,Pi.smul_apply,show X (P k)=X (Q k) by simp [Q,(Finset.mem_erase.mp hk).1],
        num_vertex,if_neg hkj.symm,smul_zero]
  rw [map_smul,Pi.smul_apply,smul_eq_mul]

theorem num_minor (e:i≠j) (he:num X P (X a) i≠0) (b:α) :
    vol X P * num X (Function.update P i a) (X b) j=
      num X P (X a) i*num X P (X b) j-num X P (X a) j*num X P (X b) i:=by
  let Q:=Function.update P i a
  have hv : num X P (X a) i=vol X Q:=num_replace X P a i
  have hz : num X Q (X a) j=0:=by
    simpa [Q,e.symm] using num_vertex X (Function.update P i a) j i
  have he':=num_exchange (P:=P) (X:=X) e (X a) a
  change _*num X Q (X a) j=_ at he'
  rw[hz,mul_zero,←num_replace,mul_comm (num X P (X a) j),←mul_add] at he'
  have hf:num X Q (X (P i)) j= -num X P (X a) j:=by
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp he'.symm).resolve_left he)
  rw[num_exchange e,←num_replace]
  change _ + _ * num X Q (X (P i)) j=_
  rw [hf];ring

end Oda.Concrete.White

