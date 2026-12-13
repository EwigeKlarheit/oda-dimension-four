import M61

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem extract (h:Raw X P) (hp:vol X P≠0) (i:Fin 4):
    ∃r:L4→+ℤ,∀x,num X P x i=vol X P*r x:=by
  choose f hf using (fun x=>h x i)
  have eq(x y:L4) : f (x+y)=f x+f y:=by
    apply mul_left_cancel₀ hp
    rw [mul_add,←hf,←hf,←hf,map_add,Pi.add_apply]
  exact ⟨⟨⟨f,by simpa using (eq 0 0).symm⟩,eq⟩,hf⟩

theorem Cloud.coordinates (H:Cloud X) {n:L4→+ℤ} (h:IsLabel X n P) (hd:Distinct P):
    ∃f:Fin 4→L4→+ℤ,
      (∀i j,f i (X (P j))=if i=j then 1 else 0) ∧
      (∀x:L4,(∑i,f i x • X (P i))=x) ∧ (∀x:L4,∑i,f i x=x 0) ∧ (∀x,f 3 x=n x):=by
  have hp:=H.independent h hd.1 hd.2.1 hd.2.2
  choose f hf using extract (H.raw h hp) hp
  have ex (x:L4):(∑i,f i x • X (P i))=x:=by
    have he:=expansion X P x
    simp only [hf,mul_smul,←Finset.smul_sum] at he
    ext j;exact mul_left_cancel₀ hp (congrFun he j)
  refine ⟨f,?_,ex,?_,?_⟩
  · intro i j;apply mul_left_cancel₀ hp
    rw[←hf,num_vertex];split <;> simp
  · intro x;simpa [Finset.sum_apply,H.ht] using congrFun (ex x) 0
  intro x
  have he:=indicated n X P x
  simp only [Fin.sum_univ_four,h 0,h 1,h 2,h 3,hf] at he
  exact mul_left_cancel₀ hp (by simpa using he)

end Oda.Concrete.White

