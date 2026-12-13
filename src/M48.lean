import M47

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem manufacture (g:Raw X P) (j:Fin 4) : ∃k,Ear X P j k:=by
  let f:L4:=fun l=>1-(if l=j then 3 else (0:ℤ))
  let x:=(frame X P).mulVec f
  have e : x 0=1:=by
    simp only [x,mulVec,dotProduct,frame,Matrix.of_apply,H.ht,one_mul,f,Finset.sum_sub_distrib]
    simp
  obtain ⟨a,ha⟩:=H.full x e
  have hx : ∃y:L4,x-X a=(2:ℤ) • y:=by
    choose y hy using fun k=>Int.modEq_iff_dvd.mp (ha k)
    exact ⟨y,funext (fun k=>hy k)⟩
  obtain ⟨y,hy⟩:=hx
  have hn(k):∃u:ℤ,num X P (X a) k=vol X P*(f k-2*u):=by
    obtain ⟨u,hu⟩:=g y k
    have he:=congrArg (fun t=>num X P t k) hy
    dsimp only [x] at he
    rw[map_sub,map_smul,num_frame,Pi.sub_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,
       smul_eq_mul,hu] at he
    exact ⟨u,by linarith only [he]⟩
  have hd:=H.pos
  have hu(k): ∃t:ℤ,-1≤t ∧ t≤1 ∧ num X P (X a) k=vol X P*t ∧ ∃u,t=f k-2*u:=by
    obtain ⟨u,hk⟩:=hn k
    have hh:=abs_le.mp (H.bound a k)
    rw[hk] at hh
    exact ⟨_,(mul_le_mul_iff_right₀ hd).mp (by simpa using hh.1),
      (mul_le_mul_iff_right₀ hd).mp (by simpa using hh.2),hk,u,rfl⟩
  have he : num X P (X a) j=0:=by
    obtain ⟨t,t₁,t₂,ht,u,hu⟩:=hu j
    simp [f] at hu
    rw[ht,show t=0 by omega,mul_zero]
  by_contra! hc
  have hr(k) : num X P (X a) k=if k=j then 0 else vol X P:=by
    by_cases h:k=j
    · rw[h,he,if_pos rfl]
    obtain ⟨t,t₁,t₂,ht,u,hu⟩:=hu k
    simp only [f,if_neg h] at hu
    rw[if_neg h,ht]
    have : t≠ -1:=fun h'=>hc k ⟨a,he,by rw[ht,h',mul_neg_one]⟩
    rw[show t=1 by omega,mul_one]
  have hm:=H.mass (X a)
  rw[H.ht,mul_one,←Finset.sum_erase_add _ _ (Finset.mem_univ j),he] at hm
  have hsum:(∑k∈Finset.univ.erase j,num X P (X a) k)=3*vol X P:=by
    calc
      _=∑_k∈Finset.univ.erase j,vol X P:=Finset.sum_congr rfl fun k h=>by rw[hr,if_neg (Finset.mem_erase.mp h).1]
      _=_:=by rw[Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ _)];simp
  omega

end Peak

end Oda.Concrete.White

