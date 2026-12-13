import M37

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

structure Scale (X:α→L4) (P:Fin 4→α) (i:Fin 4) (u:L4) (h d:ℤ) : Prop extends Peak X P where
  hp:0<h
  big:1<d
  hd:vol X P=h*d
  hu:num X P u i=h
  dv:∀x j,h∣num X P x j

def Raw (X:α→L4) (P:Fin 4→α) := ∀x j,vol X P∣num X P x j

theorem Peak.scale (H:Peak X P) (g:¬Raw X P) (i:Fin 4):∃u h d,Scale X P i u h d:=by
  obtain ⟨u,h,d,hp,pos,hd,hu,hf⟩:=H.reduce i
  refine ⟨u,h,d,H,hp,?_,hd,hu,hf⟩
  by_contra hg;have :d=1:=by omega
  rw [this,mul_one] at hd;exact g (by unfold Raw;rw[hd];exact hf)

namespace Scale
variable {u:L4} {h d m:ℤ} (F:Scale X P i u h d)
include F

theorem dir (m:ℤ) : res X P (m • u) i = h*(m%d):=by
  rw[res,map_smul,Pi.smul_apply,smul_eq_mul,F.hu,F.hd,mul_comm m h,Int.mul_emod_mul_of_pos _ _ F.hp]

theorem all (m:ℤ) (hm:m%d≠0) :
    (∑ j,res X P (m • u) j)=2*(h*d) ∧ ∀j,res X P (m • u) j≠0:=by
  have :=F.half (x:=m • u) (i:=i) (by rw [F.dir];exact mul_ne_zero F.hp.ne' hm)
  rwa[F.hd] at this

theorem wheel (j:Fin 4) : ∃A, Wheel d A ∧ ∀m,h*A m=res X P ((-m) • u) j:=by
  have pd:=F.big
  obtain ⟨k,hk⟩:=F.dv u j
  let A:=fun m:ℤ=>(-k*m)%d
  have e (m:ℤ) : h*A m=res X P ((-m) • u) j:=by
    rw[res,map_smul,Pi.smul_apply,smul_eq_mul,hk,F.hd,show -m*(h*k)=h*(-k*m) by ring,
       Int.mul_emod_mul_of_pos _ _ F.hp]
  refine ⟨A,⟨pd,?_,?_⟩,e⟩
  · intro m
    dsimp [A];rw[mul_one,Int.mul_emod _ m, Int.mul_emod (-k%d) m, Int.emod_emod]
  · intro m h0; by_contra he
    have hn: -m%d≠0:=mt Int.dvd_of_emod_eq_zero (by
      rw [dvd_neg];exact mt Int.emod_eq_zero_of_dvd he)
    exact (F.all (-m) hn).2 j (by rw[←e,h0,mul_zero])

end Scale

end Oda.Concrete.White

