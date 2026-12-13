import M34

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

def res (X:α→L4) (P:Fin 4→α) (x:L4) : L4 :=fun i=>num X P x i % vol X P
def cut (X:α→L4) (P:Fin 4→α) (x:L4) : L4 :=
  x-(frame X P).mulVec (fun i=>num X P x i/vol X P)

theorem cut_eq (X:α→L4) (P:Fin 4→α) (x:L4) :
    num X P (cut X P x)=res X P x:=by
  rw[cut,map_sub,num_frame]
  ext i;rw[Pi.sub_apply,Pi.smul_apply,smul_eq_mul];exact (Int.emod_def _ _).symm

namespace Peak
variable (H:Peak X P)
include H
theorem lo (x:L4) (i:Fin 4) : 0≤res X P x i:=Int.emod_nonneg _ H.pos.ne'

theorem hi (x:L4) (i:Fin 4) : res X P x i<vol X P:=Int.emod_lt_of_pos _ H.pos

theorem floor (h:res X P x i≠0) : 2*vol X P≤∑j,res X P x j:=by
  have hv:=H.mass (cut X P x)
  have hn:=H.small (cut X P x) (by rw [cut_eq]; exact H.lo _) (by rw[cut_eq];exact H.hi _)
  rw[cut_eq] at hv
  have hp:0<∑ j,res X P x j :=
    Finset.sum_pos' (fun j _=>H.lo _ _) ⟨i, Finset.mem_univ _, (H.lo _ _).lt_of_ne (Ne.symm h)⟩
  rw[hv] at hp ⊢
  have hh:0<cut X P x 0 := pos_of_mul_pos_right hp H.pos.le
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by omega) H.pos.le
end Peak

end Oda.Concrete.White

