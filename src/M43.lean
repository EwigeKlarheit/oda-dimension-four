import M42

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.White
open OdaXII Matrix
variable {α : Type*} {X : α → L4} {P : Fin 4 → α} {x y : L4} {i j : Fin 4} {a b : α}

namespace Peak
variable (H:Peak X P)
include H

theorem no_ear (g:¬Raw X P) (e:num X P (X a) i=0) (b:num X P (X a) j= -vol X P) : False:=by
  obtain ⟨u,h,d,F⟩:=H.scale g i
  obtain ⟨hm,he,hf⟩:=H.unit_masses u h d F
  have hp:=H.pos
  have hij:i≠j:=by intro en;rw[en] at e;omega
  let y:=cut X P u-X (P j)
  have hy:y 0=1:=by
    have h₁:=H.mass (cut X P u);rw[cut_eq,hm] at h₁
    have hh:cut X P u 0=2:=mul_left_cancel₀ hp.ne' (by rw[←h₁,mul_comm])
    rw[show y=cut X P u-X (P j) from rfl,Pi.sub_apply,hh,H.ht];norm_num
  let r:=vol X P-res X P u j
  have ht: 0<r:= sub_pos.mpr (H.hi u j)
  have ey (l):num X P y l=res X P u l-(if l=j then vol X P else 0):=by
    dsimp only [y];rw[map_sub,Pi.sub_apply,cut_eq,num_vertex]
  have es:r*num X P (X a) i<vol X P*num X P y i:=by
    rw[e,ey,if_neg hij,he,mul_zero,sub_zero];exact mul_pos hp F.hp
  refine H.impossible hy ht ?_ es (by intro en;rw[en,num_vertex,if_pos rfl] at e;omega)
  intro l
  by_cases li:i=l
  · rw[←li];exact es.le
  by_cases lj:j=l
  · rw[←lj,ey,if_pos rfl,b]
    dsimp only [r]; exact le_of_eq (by ring)
  rw [ey,if_neg (Ne.symm lj), sub_zero]
  have h₁:r≤res X P u l:=triple _ hm (fun k=>(hf k).2) he hij li lj
  exact (mul_le_mul_of_nonneg_left (abs_le.mp (H.bound a l)).2 ht.le).trans
    (by rw [mul_comm r];exact mul_le_mul_of_nonneg_left h₁ hp.le)

end Peak

end Oda.Concrete.White

