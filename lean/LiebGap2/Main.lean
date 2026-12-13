module

public import LiebGap2.FourierPositivity
public import LiebGap2.InvariantProjection
public import LiebGap2.ReciprocalTransfer
public import LiebGap2.BinaryInnerWreaths
public import LiebGap2.QuartetsAndWitnesses
public import LiebGap2.FiniteCertificates

@[expose] public section

namespace LiebGap2

theorem dominance_hierarchy : SpecGate.dominance_hierarchy :=
  hierarchy

theorem clifford_coset_averaging : SpecGate.clifford_coset_averaging :=
  averaging

theorem fourier_matrix_positivity : SpecGate.fourier_matrix_positivity :=
  matrix_positivity

theorem removing_invariant_set : SpecGate.removing_invariant_set :=
  projection

theorem binary_parity_orthogonality : SpecGate.binary_parity_orthogonality :=
  Binary.orthogonality

theorem alternating_submodule_dichotomy : SpecGate.alternating_submodule_dichotomy :=
  Binary.dichotomy

theorem parity_class_power_mean : SpecGate.parity_class_power_mean :=
  Binary.power_mean

theorem giant_kernel_structural_theorems : SpecGate.giant_kernel_structural_theorems :=
  giant_structure

theorem nonsplit_base_capacity_transfer : SpecGate.nonsplit_base_capacity_transfer :=
  Transfer.capacity

theorem split_support_holder : SpecGate.split_support_holder :=
  Transfer.split_support

theorem cubic_operator_bounds : SpecGate.cubic_operator_bounds :=
  Cubic.bounds

theorem binary_inner_wreaths_a16_a18 : SpecGate.binary_inner_wreaths_a16_a18 :=
  Binary.binary_bounds

theorem dihedral_nine_spaces_and_a4_rigidity : SpecGate.dihedral_nine_spaces_and_a4_rigidity :=
  Quartets.rigidity

theorem exact_witnesses_and_tetrahedron : SpecGate.exact_witnesses_and_tetrahedron :=
  Witness.witnesses

theorem finite_catalogue_and_certificates : SpecGate.finite_catalogue_and_certificates :=
  catalogue

end LiebGap2
