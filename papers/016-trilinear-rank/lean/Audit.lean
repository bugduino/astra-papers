import Trilinear

/-! Axiom reports for the public proof declarations in each module. -/

-- ThreeSlices
#print axioms ThreeSlices.null_dim
#print axioms ThreeSlices.hit_eq
#print axioms ThreeSlices.hit_add
#print axioms ThreeSlices.overlap
#print axioms ThreeSlices.shift
#print axioms ThreeSlices.pivot_sum
#print axioms ThreeSlices.weighted_drop
#print axioms ThreeSlices.trim
#print axioms ThreeSlices.hit_full
#print axioms ThreeSlices.vol_sum
#print axioms ThreeSlices.vol_ker
#print axioms ThreeSlices.vol_pos
#print axioms ThreeSlices.spacecard
#print axioms ThreeSlices.cardinal
#print axioms ThreeSlices.mass_pos
#print axioms ThreeSlices.mass_flip
#print axioms ThreeSlices.arank_flip
#print axioms ThreeSlices.tangent
#print axioms ThreeSlices.averaged
#print axioms ThreeSlices.double_count
#print axioms ThreeSlices.select_fiber
#print axioms ThreeSlices.weighted
#print axioms ThreeSlices.three
#print axioms ThreeSlices.decomposition
#print axioms ThreeSlices.slice_bound_weighted
#print axioms ThreeSlices.slice_bound

-- Balance
#print axioms ThreeSlices.Law.mean_point
#print axioms ThreeSlices.Law.mean_coin
#print axioms ThreeSlices.Law.sub_mean
#print axioms ThreeSlices.Law.mean_mix
#print axioms ThreeSlices.split
#print axioms ThreeSlices.tilted_le
#print axioms ThreeSlices.balanced

-- Moment
#print axioms ThreeSlices.transform
#print axioms ThreeSlices.pivot_average
#print axioms ThreeSlices.maximum_step

-- Admissible
#print axioms ThreeSlices.Admissible.slices
#print axioms ThreeSlices.ContractionSlices.trilinear
#print axioms ThreeSlices.Admissible.flip
#print axioms ThreeSlices.Admissible.flip_last
#print axioms ThreeSlices.tiltedRank_pairs
#print axioms ThreeSlices.admissible_of_subspaces
#print axioms ThreeSlices.Slices.subspaces
#print axioms ThreeSlices.Slices.to_admissible
#print axioms ThreeSlices.admissible_first
#print axioms ThreeSlices.balanced_admissible
#print axioms ThreeSlices.admissible_bound_weighted

-- Averages
#print axioms ThreeSlices.av_const
#print axioms ThreeSlices.av_le
#print axioms ThreeSlices.av_lt
#print axioms ThreeSlices.av_mul
#print axioms ThreeSlices.av_add
#print axioms ThreeSlices.av_div
#print axioms ThreeSlices.av_shift
#print axioms ThreeSlices.av_product
#print axioms ThreeSlices.av_holder
#print axioms ThreeSlices.hh_pos
#print axioms ThreeSlices.hh_le
#print axioms ThreeSlices.squeeze_moment

-- Geometry
#print axioms ThreeSlices.Floor.left
#print axioms ThreeSlices.Floor.right
#print axioms ThreeSlices.hit_zero_iff
#print axioms ThreeSlices.kernel_maps
#print axioms ThreeSlices.Floor.kernel
#print axioms ThreeSlices.bits_pow
#print axioms ThreeSlices.bits_pos
#print axioms ThreeSlices.zeroMass_nn
#print axioms ThreeSlices.zeroMass_pow
#print axioms ThreeSlices.Floor.zero

-- Joint
#print axioms ThreeSlices.weight_pow
#print axioms ThreeSlices.weight_le
#print axioms ThreeSlices.proj_bound
#print axioms ThreeSlices.proj_two
#print axioms ThreeSlices.joint_zero

-- Induction
#print axioms ThreeSlices.moment

-- Rigidity
#print axioms ThreeSlices.moment_rule
#print axioms ThreeSlices.pivot_tight
#print axioms ThreeSlices.eq_at_sq
#print axioms ThreeSlices.eq_iterate
#print axioms ThreeSlices.hit_vanish
#print axioms ThreeSlices.strict_pair
#print axioms ThreeSlices.moment_strict

-- Price
#print axioms ThreeSlices.Optimal.unique
#print axioms ThreeSlices.Optimal.floor
#print axioms ThreeSlices.optimal_exists
#print axioms ThreeSlices.Optimal.positive
#print axioms ThreeSlices.Optimal.scaled

-- MainBounds
#print axioms ThreeSlices.momentAt_eq
#print axioms ThreeSlices.weighted_moment
#print axioms ThreeSlices.weighted_strict
#print axioms ThreeSlices.unequal_bound
#print axioms ThreeSlices.test_mem
#print axioms ThreeSlices.test_value
#print axioms ThreeSlices.priceDen_pos
#print axioms ThreeSlices.log_conversion
#print axioms ThreeSlices.price_bound
#print axioms ThreeSlices.uniform_den
#print axioms ThreeSlices.sharp_uniform

-- HolderStep
#print axioms ThreeSlices.hMean_pos
#print axioms ThreeSlices.hBase_pos
#print axioms ThreeSlices.hWeight_bounds
#print axioms ThreeSlices.hBase_eq
#print axioms ThreeSlices.hBase_two
#print axioms ThreeSlices.hBase_improves
#print axioms ThreeSlices.hWeight_factor
#print axioms ThreeSlices.hBase_improves_rpow
#print axioms ThreeSlices.hWeight_factor_norm

-- HolderApply
#print axioms ThreeSlices.holder_bound
#print axioms ThreeSlices.holder_strict

-- CharBias
#print axioms ThreeSlices.exists_nontrivial_char
#print axioms ThreeSlices.char_sum_functional
#print axioms ThreeSlices.charBias_eq_probability
#print axioms ThreeSlices.charBias_flip
#print axioms ThreeSlices.charBias_flip_last
#print axioms ThreeSlices.arank_eq_charBias
#print axioms ThreeSlices.arank_flip_last
#print axioms ThreeSlices.charBias_eq_rank_average

-- Blocks
#print axioms ThreeSlices.blockMap_apply
#print axioms ThreeSlices.blocks_apply
#print axioms ThreeSlices.blocks_form
#print axioms ThreeSlices.mem_active
#print axioms ThreeSlices.blockMap_rank
#print axioms ThreeSlices.exists_active
#print axioms ThreeSlices.blocks_rank
#print axioms ThreeSlices.rk_le_of_map_le
#print axioms ThreeSlices.blocks_lower
#print axioms ThreeSlices.sum_active_binary
#print axioms ThreeSlices.sum_active
#print axioms ThreeSlices.blocks_moment
#print axioms ThreeSlices.blocks_mass
#print axioms ThreeSlices.blocks_arank
#print axioms ThreeSlices.blocks_arank_one
#print axioms ThreeSlices.blocks_constant
#print axioms ThreeSlices.blocks_dim
#print axioms ThreeSlices.blocks_expansion

-- BlocksSharp
#print axioms ThreeSlices.blocks_admissible
#print axioms ThreeSlices.blocks_slices_lower
#print axioms ThreeSlices.blocks_uniform_sharp
#print axioms ThreeSlices.blocks_weighted_sharp
#print axioms ThreeSlices.blocks_coefficient
#print axioms ThreeSlices.blocks_bit_tilted
#print axioms ThreeSlices.blocks_bit_law
#print axioms ThreeSlices.blocks_bit_no_deterministic

-- Fibers16
#print axioms ThreeSlices.fiber_card_eq
#print axioms ThreeSlices.zero_full
#print axioms ThreeSlices.subspace_lower

-- Spectrum
#print axioms ThreeSlices.spectrum

-- Structure16
#print axioms ThreeSlices.minima_basis

-- NormalForm
#print axioms ThreeSlices.BlockForm.of_basis
#print axioms ThreeSlices.BlockForm.lower
#print axioms ThreeSlices.BlockForm.moment
#print axioms ThreeSlices.BlockForm.basis
#print axioms ThreeSlices.BlockForm.dim

-- Equality
#print axioms ThreeSlices.bits_binary
#print axioms ThreeSlices.classify
#print axioms ThreeSlices.block_optimal
#print axioms ThreeSlices.equality_iff

-- Lift
#print axioms ThreeSlices.Floor.on_restriction
#print axioms ThreeSlices.lift_both

-- Trilinear
#print axioms ThreeSlices.triBlocks_iff
#print axioms ThreeSlices.trilinear_equality
#print axioms ThreeSlices.improved_price
#print axioms ThreeSlices.three_prices
