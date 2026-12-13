import M36

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem unit (i:Fin 4) :
    ∃u:L4,0<num X P u i ∧ ∀x, num X P u i ∣ num X P x i:=by
  let f : ℤ→Prop := fun h=>0<h ∧ ∃x:L4,num X P x i=h
  have hev : f (vol X P) :=⟨H.pos,X (P i),by simp[num_vertex]⟩
  obtain ⟨m,⟨hm,u,hu⟩,hs⟩:=Int.exists_least_of_bdd (P:=f) ⟨0,fun _ h=>h.1.le⟩ ⟨_,hev⟩
  refine ⟨u,hu.symm ▸ hm,?_⟩
  intro x;rw[hu]
  apply Int.dvd_of_emod_eq_zero
  by_contra ne
  have :=Int.emod_nonneg (num X P x i) hm.ne'
  have lt:=Int.emod_lt_of_pos (num X P x i) hm
  refine lt.not_ge (hs _ ⟨by omega,x-(num X P x i/m) • u,?_⟩)
  rw[map_sub,map_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hu,Int.emod_def,mul_comm]

theorem reduce (i:Fin 4) :
    ∃u:L4,∃h d:ℤ,0<h ∧ 0<d ∧ vol X P=h*d ∧ num X P u i=h ∧ ∀x j, h∣num X P x j:=by
  obtain ⟨u,hp,hu⟩:= H.unit i
  let h:=num X P u i
  obtain ⟨d,hd⟩:h∣vol X P:=by simpa [h,num_vertex] using hu (X (P i))
  have pos:0<d:=pos_of_mul_pos_right (hd ▸ H.pos : 0<h*d) hp.le
  refine ⟨u,h,d,hp,pos,hd,rfl,?_⟩
  intro x j
  have hy:vol X P∣num X P (d • x) i:=by
    obtain ⟨k,hk⟩:=hu x
    use k;rw[map_smul,Pi.smul_apply,smul_eq_mul,hk,hd];dsimp [h];ring
  obtain ⟨k,hk⟩:=H.same_zero hy j
  rw[map_smul,Pi.smul_apply,smul_eq_mul,hd] at hk
  exact ⟨k,mul_left_cancel₀ pos.ne' (by rw[hk];ring)⟩

end Peak

end Oda.Concrete.White

