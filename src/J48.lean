import J47

noncomputable section
set_option autoImplicit false
namespace Oda.Concrete.Smooth
open Oda.Parity Oda.Parity.Wall OdaXII Oda.Assembly
variable {I : Type*} [Fintype I] {V : Finset L4} {z : L4} {S : Smooth V I}
variable {p : L4 →+ ℤ} {a b : I → ℤ} {u v w : I → ℝ} {x y : ℝ}

namespace Board
open Oda.Concrete.Planar
variable {i j h k l : I} {v w : V} {x y d : L4} {t r : ℤ} (M : S.Board v i j h k)
include M


omit [Fintype I] M in
theorem axis_site {P : Pad} (he : P.axis = axis S i j) (x : L4) :
    P.site x ↔ S.sl i x = S.sl i P.a ∧ S.sl j x = S.sl j P.a := by
  rw [Pad.site,Pad.on,he,← map_sub,mem_int,map_sub,map_sub];simp [sl,sub_eq_zero]

omit [Fintype I] M in
theorem axis_on {P : Pad} (he : P.axis = axis S i j) (x : R4) :
    P.on x ↔ (Walls.bank S i).r x = S.sl i P.a ∧ (Walls.bank S j).r x = S.sl j P.a := by
  rw [Pad.on,he,mem_axis,map_sub,map_sub,Walls.bank_real,Walls.bank_real]
  simp [sl,normal,extend_at,sub_eq_zero]

theorem to_int (hd : embed d ∈ axis S i j) :
    d = (-S.row h d) • S.step v h + (-S.row k d) • S.step v k := by
  apply embed_inj
  change embed d = embed _
  rw [map_add,map_zsmul,map_zsmul,←Int.cast_smul_eq_zsmul ℝ,←Int.cast_smul_eq_zsmul ℝ]
  simpa only [normal,extend_at,Int.cast_neg] using M.coords hd

theorem axis_sl (hl : S.sl i x=S.sl i y) (hm : S.sl j x = S.sl j y) (k₀ : I) :
    S.sl k₀ x = S.sl k₀ y + (S.sl h x-S.sl h y)*S.speed v (S.row k₀) h +
        (S.sl k x - S.sl k y)*S.speed v (S.row k₀) k := by
  have hd : embed (x-y) ∈ axis S i j := by
    rw [mem_int,map_sub,map_sub];unfold sl at *;constructor <;> omega
  have he := congrArg (S.row k₀) (M.to_int hd)
  rw [map_add,map_zsmul,map_zsmul] at he
  simp only [map_sub,zsmul_eq_mul,Int.cast_id] at he
  unfold sl speed;linarith

theorem tandem (ht : S.sl i x = S.sl i y) (hh : S.sl h x = S.sl h y)
    (hk : S.sl k x = S.sl k y) :
    x = y+(S.sl j x-S.sl j y) • S.step v j := by
  apply S.step_match M.j0
  intro l hl hn
  rcases M.all_rows hl with rfl|rfl|rfl|rfl <;> first | assumption | contradiction

end Board

end Oda.Concrete.Smooth

