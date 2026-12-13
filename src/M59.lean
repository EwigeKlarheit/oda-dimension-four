import M58

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

theorem raw_move {Q:Fin 4→α} (h:Raw X Q) (hp:vol X Q≠0) (e:∀i,∃j,P j=Q i):
    Raw X P:=by
  intro x j
  have hn:=congrArg (fun y=>num X P y j) (expansion X Q x)
  dsimp only at hn
  rw [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hn
  choose t ht using h x
  have eq:num X P x j=∑i,t i*num X P (X (Q i)) j:=by
    apply mul_left_cancel₀ hp
    rw[←hn,Finset.mul_sum];exact Finset.sum_congr rfl fun i _=>by
      rw[map_smul,Pi.smul_apply,smul_eq_mul,ht,mul_assoc]
  rw[eq]
  apply Finset.dvd_sum
  intro i _
  obtain ⟨k,hk⟩:=e i
  rw[←hk,num_vertex]
  apply dvd_mul_of_dvd_right
  split <;>simp

theorem Cloud.raw (H:Cloud X) {n:L4→+ℤ} (h:IsLabel X n P) (hp:vol X P≠0):
    Raw X P:=by
  rcases hp.lt_or_gt with e|e
  · let E:=Equiv.swap (0:Fin 4) 1
    let Q:=P ∘ E
    have hh:IsLabel X n Q:=by
      intro j;change n (X (P (E j)))=_
      rw [h (E j)]
      congr 1;fin_cases j <;>decide
    have eq:vol X Q= -vol X P:=by
      change ((frame X P)ᵀ.submatrix (Equiv.swap 0 1) id)ᵀ.det=_
      rw [det_transpose,det_permute,Equiv.Perm.sign_swap (by decide : (0:Fin 4)≠1),det_transpose]
      simp [vol]
    have hv:0<vol X Q:=by omega
    exact raw_move (Simplex.raw ⟨H,hv⟩ hh) hv.ne' (fun i=>⟨E i,rfl⟩)
  exact Simplex.raw ⟨H,e⟩ h

end Oda.Concrete.White

