module

import CodeWhole
import CutEncode
import Exact
import PoissonCountPGF

-- ArrowIntegral
#print axioms RenewalSymmetry.Segment.cont_spec
#print axioms RenewalSymmetry.Segment.good_iff_tail
#print axioms RenewalSymmetry.Segment.cont_meas
#print axioms RenewalSymmetry.Segment.integral_head
#print axioms RenewalSymmetry.Segment.mask_meas
#print axioms RenewalSymmetry.Segment.weight_meas
#print axioms RenewalSymmetry.Segment.weight_step
#print axioms RenewalSymmetry.Segment.weight_integral
#print axioms RenewalSymmetry.Segment.gaps_positive
#print axioms RenewalSymmetry.Segment.integrate_cut
#print axioms RenewalSymmetry.Segment.duration_integral
#print axioms RenewalSymmetry.Segment.expand_aux
#print axioms RenewalSymmetry.Segment.block_expand
#print axioms RenewalSymmetry.Segment.gaps_transform

-- CodeArrows
#print axioms RenewalSymmetry.Arrows.letter_mean
#print axioms RenewalSymmetry.Arrows.letter_positive
#print axioms RenewalSymmetry.Arrows.color_bridge
#print axioms RenewalSymmetry.Arrows.compression_bridge

-- CodeBorel
#print axioms RenewalSymmetry.Segment.retract_standard

-- CodeBridge
#print axioms RenewalSymmetry.Segment.Compression.zip_radius
#print axioms RenewalSymmetry.Segment.Compression.unzip_radius

-- CodeChain
#print axioms RenewalSymmetry.Arrows.data_diffuse
#print axioms RenewalSymmetry.Arrows.reaches_bridge
#print axioms RenewalSymmetry.Arrows.exponential_bridge
#print axioms RenewalSymmetry.Arrows.marked_isomorphism

-- CodeCompression
#print axioms RenewalSymmetry.Segment.joint_sample
#print axioms RenewalSymmetry.Segment.compression_exists

-- CodeConditional
#print axioms RenewalSymmetry.Arrows.piece_conditioning
#print axioms RenewalSymmetry.Arrows.piece_inverse

-- CodeDiffuse
#print axioms RenewalSymmetry.Segment.prefix_diffuse
#print axioms RenewalSymmetry.Segment.gaps_diffuse
#print axioms RenewalSymmetry.Arrows.boundary_diffuse
#print axioms RenewalSymmetry.Arrows.boundary_positive

-- CodeDirection
#print axioms RenewalSymmetry.Segment.orient_len
#print axioms RenewalSymmetry.Segment.orient_twice
#print axioms RenewalSymmetry.Segment.orient_roll
#print axioms RenewalSymmetry.Segment.look_mirror
#print axioms RenewalSymmetry.Segment.orient_mirror
#print axioms RenewalSymmetry.Segment.mirror_orient
#print axioms RenewalSymmetry.Segment.untied_ae

-- CodeDisintegration
#print axioms RenewalSymmetry.Segment.conditional_sampler
#print axioms RenewalSymmetry.Segment.Compression.stationary_conditional

-- CodeDomain
#print axioms RenewalSymmetry.Segment.RadiusOne.regular_series
#print axioms RenewalSymmetry.Segment.RadiusOne.domain_meas
#print axioms RenewalSymmetry.Segment.RadiusOne.domain_full
#print axioms RenewalSymmetry.Segment.RadiusOne.cert_meas
#print axioms RenewalSymmetry.Segment.RadiusOne.cert_cover
#print axioms RenewalSymmetry.Segment.RadiusOne.locality
#print axioms RenewalSymmetry.Segment.RadiusOne.toOn

-- CodeFibers
#print axioms RenewalSymmetry.Segment.condition_uniform
#print axioms RenewalSymmetry.Segment.condition_reflection
#print axioms RenewalSymmetry.Segment.Compression.fiber

-- CodeFull
#print axioms RenewalSymmetry.Segment.Compression.regular_meas
#print axioms RenewalSymmetry.Segment.Compression.complete_meas
#print axioms RenewalSymmetry.Segment.Compression.regular_ae
#print axioms RenewalSymmetry.Segment.Compression.complete_ae

-- CodeJoint
#print axioms RenewalSymmetry.Segment.Compression.recover_totals
#print axioms RenewalSymmetry.Segment.Compression.replay_meas
#print axioms RenewalSymmetry.Segment.Compression.joint_stationary

-- CodeKernel
#print axioms UniversalPoisson.Codes.Code.sample_meas
#print axioms UniversalPoisson.Codes.Code.encode_meas
#print axioms UniversalPoisson.Codes.Code.uniform
#print axioms UniversalPoisson.Codes.Code.value
#print axioms UniversalPoisson.Codes.diffuse_embedding

-- CodeMarked
#print axioms RenewalSymmetry.Arrows.letterLen_meas
#print axioms RenewalSymmetry.Arrows.letterRev_inv
#print axioms RenewalSymmetry.Arrows.flip_marked_left
#print axioms RenewalSymmetry.Arrows.flip_marked_right
#print axioms RenewalSymmetry.Arrows.letter_prob
#print axioms RenewalSymmetry.Arrows.letter_length
#print axioms RenewalSymmetry.Arrows.letter_reverse
#print axioms RenewalSymmetry.Arrows.letter_colors
#print axioms RenewalSymmetry.Arrows.letter_parsing
#print axioms RenewalSymmetry.Arrows.piece_prob
#print axioms RenewalSymmetry.Arrows.piece_length
#print axioms RenewalSymmetry.Arrows.piece_reverse
#print axioms RenewalSymmetry.Arrows.letter_compression
#print axioms RenewalSymmetry.Arrows.piece_compression

-- CodeMarkedBridge
#print axioms RenewalSymmetry.Arrows.letter_mean_finite
#print axioms RenewalSymmetry.Arrows.gap_mean
#print axioms RenewalSymmetry.Arrows.gap_mean_finite
#print axioms RenewalSymmetry.Arrows.arrow_bridge
#print axioms RenewalSymmetry.Arrows.marked_bridge

-- CodeNoise
#print axioms RenewalSymmetry.Segment.Colors.marked
#print axioms RenewalSymmetry.Segment.residual_meas
#print axioms RenewalSymmetry.Segment.merge_first
#print axioms RenewalSymmetry.Segment.residual_joint
#print axioms RenewalSymmetry.Segment.marked_law
#print axioms RenewalSymmetry.Segment.duration_relabel
#print axioms RenewalSymmetry.Segment.marked_duration
#print axioms RenewalSymmetry.Segment.residual_total
#print axioms RenewalSymmetry.Segment.record_compression

-- CodeOrientation
#print axioms RenewalSymmetry.Segment.iid_wise
#print axioms RenewalSymmetry.Segment.choose_on_event
#print axioms RenewalSymmetry.Segment.lookRight_meas
#print axioms RenewalSymmetry.Segment.orient_meas
#print axioms RenewalSymmetry.Segment.orientAt_law
#print axioms RenewalSymmetry.Segment.orient_finite
#print axioms RenewalSymmetry.Segment.orient_law

-- CodeProduct
#print axioms RenewalSymmetry.Segment.Compression.fixed_decoding
#print axioms RenewalSymmetry.Segment.Compression.conditional_product

-- CodeQuantile
#print axioms UniversalPoisson.Codes.quantile_facts
#print axioms UniversalPoisson.Codes.cdf_joint
#print axioms UniversalPoisson.Codes.quantile_joint
#print axioms UniversalPoisson.Codes.quantile_law

-- CodeRadius
#print axioms RenewalSymmetry.Segment.RadiusOne.positions
#print axioms RenewalSymmetry.Segment.RadiusOne.target_good
#print axioms RenewalSymmetry.Segment.RadiusOne.points
#print axioms RenewalSymmetry.Segment.RadiusOne.centered
#print axioms RenewalSymmetry.Segment.RadiusOne.stable
#print axioms RenewalSymmetry.Segment.RadiusOne.moves
#print axioms RenewalSymmetry.Segment.RadiusOne.flips
#print axioms RenewalSymmetry.Segment.RadiusOne.trim

-- CodeReach
#print axioms RenewalSymmetry.Arrows.common_gaps
#print axioms RenewalSymmetry.Arrows.common_bridge
#print axioms RenewalSymmetry.Arrows.first_success_bridge

-- CodeRegular
#print axioms RenewalSymmetry.Segment.Compression.Regular.roll
#print axioms RenewalSymmetry.Segment.Compression.Regular.mirror
#print axioms RenewalSymmetry.Segment.Compression.Regular.unzip_zip
#print axioms RenewalSymmetry.Segment.Compression.Regular.complete
#print axioms RenewalSymmetry.Segment.Compression.Complete.roll
#print axioms RenewalSymmetry.Segment.Compression.Complete.length
#print axioms RenewalSymmetry.Segment.Compression.Complete.unzip_mirror
#print axioms RenewalSymmetry.Segment.Compression.Complete.mirror

-- CodeResidual
#print axioms RenewalSymmetry.Segment.diffuse_version
#print axioms RenewalSymmetry.Segment.residual_diffuse
#print axioms RenewalSymmetry.Segment.residual_kernel

-- CodeStationaryMarks
#print axioms RenewalSymmetry.Segment.independent_phase
#print axioms RenewalSymmetry.Segment.decorateTape_law
#print axioms RenewalSymmetry.Segment.decorateState_law

-- CodeTape
#print axioms RenewalSymmetry.Segment.Compression.pack_meas
#print axioms RenewalSymmetry.Segment.Compression.zip_meas
#print axioms RenewalSymmetry.Segment.Compression.unzip_meas
#print axioms RenewalSymmetry.Segment.Compression.zip_roll
#print axioms RenewalSymmetry.Segment.Compression.unzip_roll
#print axioms RenewalSymmetry.Segment.Compression.zip_len
#print axioms RenewalSymmetry.Segment.Compression.zip_mirror
#print axioms RenewalSymmetry.Segment.Compression.unzip_mirror
#print axioms RenewalSymmetry.Segment.Compression.zip_local
#print axioms RenewalSymmetry.Segment.Compression.unzip_local
#print axioms RenewalSymmetry.Segment.Compression.zip_iid
#print axioms RenewalSymmetry.Segment.Compression.unzip_iid

-- CodeUniformReal
#print axioms UniversalPoisson.Codes.unit_seed
#print axioms UniversalPoisson.Codes.unit_cdf
#print axioms UniversalPoisson.Codes.cdf_mono
#print axioms UniversalPoisson.Codes.cdf_bounds
#print axioms UniversalPoisson.Codes.cdf_limit
#print axioms UniversalPoisson.Codes.cdf_top
#print axioms UniversalPoisson.Codes.cdf_bot
#print axioms UniversalPoisson.Codes.cdf_cont

-- CodeWhole
#print axioms RenewalSymmetry.Arrows.piece_mean_finite
#print axioms RenewalSymmetry.Arrows.piece_positive
#print axioms RenewalSymmetry.Arrows.stationary_observed
#print axioms RenewalSymmetry.Arrows.stationary_records

-- CutDensity
#print axioms RenewalSymmetry.Cut.span_ac
#print axioms RenewalSymmetry.Cut.conditional_ac
#print axioms RenewalSymmetry.Cut.clean_kernel

-- CutEncode
#print axioms RenewalSymmetry.Cut.Marking.take_law
#print axioms RenewalSymmetry.Cut.Marking.reverse
#print axioms RenewalSymmetry.Cut.sample_law
#print axioms RenewalSymmetry.Cut.Reversible.rev_mp
#print axioms RenewalSymmetry.Cut.Reversible.fg
#print axioms RenewalSymmetry.Cut.uniform_adds
#print axioms RenewalSymmetry.Cut.seed_coord
#print axioms RenewalSymmetry.Cut.given_span
#print axioms RenewalSymmetry.Cut.pair_marks
#print axioms RenewalSymmetry.Cut.mark_group

-- Decoration
#print axioms RenewalSymmetry.Segment.Decoration.probability
#print axioms RenewalSymmetry.Segment.Decoration.support
#print axioms RenewalSymmetry.Segment.mask_transform
#print axioms RenewalSymmetry.Segment.Decoration.transform
#print axioms RenewalSymmetry.Segment.real_transform_pos
#print axioms RenewalSymmetry.Segment.same_gap_law

-- Exact
#print axioms RenewalSymmetry.renewal_exact
#print axioms RenewalSymmetry.spinka_exact

-- ForwardLocations
#print axioms RenewalSymmetry.Forward.weight_meas
#print axioms RenewalSymmetry.Forward.locations
#print axioms RenewalSymmetry.Forward.positive_iff
#print axioms RenewalSymmetry.Forward.weight_eq

-- ForwardPoisson
#print axioms RenewalSymmetry.Forward.translate_weight
#print axioms RenewalSymmetry.Forward.to_arrivals
#print axioms RenewalSymmetry.Forward.homogeneous

-- ForwardSequence
#print axioms RenewalSymmetry.Forward.split_law
#print axioms RenewalSymmetry.Forward.fresh_law
#print axioms RenewalSymmetry.Forward.seq_meas
#print axioms RenewalSymmetry.Forward.pair_law
#print axioms RenewalSymmetry.Forward.unsplit_meas
#print axioms RenewalSymmetry.Forward.unsplit_split
#print axioms RenewalSymmetry.Forward.future_law

-- ForwardWait
#print axioms RenewalSymmetry.Forward.turn_gap
#print axioms RenewalSymmetry.Forward.wait_law
#print axioms RenewalSymmetry.Forward.exp_mean

-- HalfSeries
#print axioms RenewalSymmetry.coeff_zero
#print axioms RenewalSymmetry.coeff_pos
#print axioms RenewalSymmetry.coeff_le
#print axioms RenewalSymmetry.coeff_step
#print axioms RenewalSymmetry.twice_moment
#print axioms RenewalSymmetry.twice_step
#print axioms RenewalSymmetry.conv_eq_one
#print axioms RenewalSymmetry.dominated
#print axioms RenewalSymmetry.conv_series
#print axioms RenewalSymmetry.series_range
#print axioms RenewalSymmetry.series_square
#print axioms RenewalSymmetry.firstHit_series
#print axioms RenewalSymmetry.halfSeries_eq
#print axioms RenewalSymmetry.halfSeries_bounds
#print axioms RenewalSymmetry.transfer
#print axioms RenewalSymmetry.transforms_equal
#print axioms RenewalSymmetry.common_hit

-- HazardBlend
#print axioms RenewalSymmetry.Hazard.blend_continuous
#print axioms RenewalSymmetry.Hazard.blend_estimate
#print axioms RenewalSymmetry.Hazard.blend_smooth

-- HazardBounds
#print axioms RenewalSymmetry.Hazard.survival_nonneg
#print axioms RenewalSymmetry.Hazard.survival_antitone
#print axioms RenewalSymmetry.Hazard.rate_measurable
#print axioms RenewalSymmetry.Hazard.Bounds.increment
#print axioms RenewalSymmetry.Hazard.Bounds.iterate
#print axioms RenewalSymmetry.Hazard.Bounds.compare
#print axioms RenewalSymmetry.Hazard.Bounds.survival_shift
#print axioms RenewalSymmetry.Hazard.Bounds.success_le

-- HazardBridge
#print axioms RenewalSymmetry.Hazard.lower_early
#print axioms RenewalSymmetry.Hazard.Seed.lower_late
#print axioms RenewalSymmetry.Hazard.Seed.lower

-- HazardChain
#print axioms RenewalSymmetry.Hazard.GapData.reaches
#print axioms RenewalSymmetry.Hazard.GapData.arrow
#print axioms RenewalSymmetry.Hazard.renewal_chain
#print axioms RenewalSymmetry.Hazard.renewal_coarsenings

-- HazardChoose
#print axioms RenewalSymmetry.Hazard.tilt_strict
#print axioms RenewalSymmetry.Hazard.select_fraction
#print axioms RenewalSymmetry.Hazard.fraction_le

-- HazardCommon
#print axioms RenewalSymmetry.Hazard.Bounds.hit_probability
#print axioms RenewalSymmetry.Hazard.Bounds.hit_positive
#print axioms RenewalSymmetry.Hazard.Bounds.hit_transform
#print axioms RenewalSymmetry.Hazard.Bounds.reaches
#print axioms RenewalSymmetry.Hazard.common_hit_transforms
#print axioms RenewalSymmetry.Hazard.common_hit_laws
#print axioms RenewalSymmetry.Hazard.common_law

-- HazardCompare
#print axioms RenewalSymmetry.Hazard.conv_mass
#print axioms RenewalSymmetry.Hazard.mono_conv
#print axioms RenewalSymmetry.Hazard.first_equation
#print axioms RenewalSymmetry.Hazard.contraction
#print axioms RenewalSymmetry.Hazard.upper_comparison
#print axioms RenewalSymmetry.Hazard.lower_comparison

-- HazardConvert
#print axioms RenewalSymmetry.Hazard.survival_mono
#print axioms RenewalSymmetry.Hazard.survival_upper
#print axioms RenewalSymmetry.Hazard.survival_lower
#print axioms RenewalSymmetry.Hazard.bounds_of_envelopes
#print axioms RenewalSymmetry.Hazard.Seed.bounds

-- HazardEnvelope
#print axioms RenewalSymmetry.Hazard.PDF.add
#print axioms RenewalSymmetry.Hazard.PDF.le
#print axioms RenewalSymmetry.Hazard.PDF.restrict_le
#print axioms RenewalSymmetry.Hazard.exponential_pdf
#print axioms RenewalSymmetry.Hazard.finite_smul_ofReal
#print axioms RenewalSymmetry.Hazard.envelope_finite
#print axioms RenewalSymmetry.Hazard.envelope_pdf
#print axioms RenewalSymmetry.Hazard.profile_le
#print axioms RenewalSymmetry.Hazard.survival_smul
#print axioms RenewalSymmetry.Hazard.envelope_survival

-- HazardExponential
#print axioms RenewalSymmetry.Hazard.exponential_cdf
#print axioms RenewalSymmetry.Hazard.exponential_positive
#print axioms RenewalSymmetry.Hazard.exponential_probability
#print axioms RenewalSymmetry.Hazard.exponential_survival
#print axioms RenewalSymmetry.Hazard.exponential_bounds
#print axioms RenewalSymmetry.Hazard.Bounds.weaken
#print axioms RenewalSymmetry.Hazard.to_exponential

-- HazardFirst
#print axioms RenewalSymmetry.Hazard.positive_first
#print axioms RenewalSymmetry.Hazard.split
#print axioms RenewalSymmetry.Hazard.positive_split
#print axioms RenewalSymmetry.Hazard.probability_split
#print axioms RenewalSymmetry.Hazard.ltVal_split
#print axioms RenewalSymmetry.Hazard.first_transform
#print axioms RenewalSymmetry.Hazard.success_transform
#print axioms RenewalSymmetry.Hazard.success_ne

-- HazardInterior
#print axioms RenewalSymmetry.Hazard.inside_meas
#print axioms RenewalSymmetry.Hazard.last_spec
#print axioms RenewalSymmetry.Hazard.integral_last
#print axioms RenewalSymmetry.Hazard.total_meas
#print axioms RenewalSymmetry.Hazard.interior_transform
#print axioms RenewalSymmetry.Hazard.interior_nonneg
#print axioms RenewalSymmetry.Hazard.right_integral
#print axioms RenewalSymmetry.Hazard.factor_transform

-- HazardInterval
#print axioms RenewalSymmetry.Hazard.PDF.le_of_ae
#print axioms RenewalSymmetry.Hazard.PDF.ae_of_le
#print axioms RenewalSymmetry.Hazard.PDF.uniform
#print axioms RenewalSymmetry.Hazard.PDF.lower
#print axioms RenewalSymmetry.Hazard.interval_mass
#print axioms RenewalSymmetry.Hazard.PDF.positive_point
#print axioms RenewalSymmetry.Hazard.interval_lower

-- HazardLifted
#print axioms RenewalSymmetry.Hazard.lifted_eq
#print axioms RenewalSymmetry.Hazard.measurable_lifted
#print axioms RenewalSymmetry.Hazard.convolution_envelope
#print axioms RenewalSymmetry.Hazard.tilt_cdf
#print axioms RenewalSymmetry.Hazard.Seed.cdf_zero
#print axioms RenewalSymmetry.Hazard.first_probability

-- HazardLower
#print axioms RenewalSymmetry.Hazard.exp_factor
#print axioms RenewalSymmetry.Hazard.subsolution_algebra
#print axioms RenewalSymmetry.Hazard.Seed.lower_pointwise
#print axioms RenewalSymmetry.Hazard.lower_finite
#print axioms RenewalSymmetry.Hazard.lower_pdf
#print axioms RenewalSymmetry.Hazard.Seed.lower_convolution

-- HazardMean
#print axioms RenewalSymmetry.Hazard.HasExpMoment.finite_mean
#print axioms RenewalSymmetry.Hazard.exponential_tilt
#print axioms RenewalSymmetry.Hazard.exponential_moment
#print axioms RenewalSymmetry.Hazard.GapData.finite_mean
#print axioms RenewalSymmetry.Hazard.exponential_data

-- HazardMoment
#print axioms RenewalSymmetry.Hazard.tilt_le
#print axioms RenewalSymmetry.Hazard.tilt_zero
#print axioms RenewalSymmetry.Hazard.small_tilt
#print axioms RenewalSymmetry.Hazard.first_moment
#print axioms RenewalSymmetry.Hazard.nonempty_tail
#print axioms RenewalSymmetry.Hazard.first_unbounded

-- HazardPairs
#print axioms RenewalSymmetry.Hazard.pair_meas
#print axioms RenewalSymmetry.Hazard.cost_meas
#print axioms RenewalSymmetry.Hazard.pair_transform
#print axioms RenewalSymmetry.Hazard.two_integral
#print axioms RenewalSymmetry.Hazard.pair_mass
#print axioms RenewalSymmetry.Hazard.pair_positive
#print axioms RenewalSymmetry.Hazard.pair_upper
#print axioms RenewalSymmetry.Hazard.internal_meas
#print axioms RenewalSymmetry.Hazard.skip_two
#print axioms RenewalSymmetry.Hazard.expense_step

-- HazardSeed
#print axioms RenewalSymmetry.Hazard.Seed.nonzero
#print axioms RenewalSymmetry.Hazard.Seed.failure_ne
#print axioms RenewalSymmetry.Hazard.Seed.small
#print axioms RenewalSymmetry.Hazard.choose_seed

-- HazardSegmentMoment
#print axioms RenewalSymmetry.Hazard.sum_two_step
#print axioms RenewalSymmetry.Hazard.unrestricted_cost
#print axioms RenewalSymmetry.Hazard.expense_finite
#print axioms RenewalSymmetry.Hazard.interior_moment
#print axioms RenewalSymmetry.Hazard.segment_moment

-- HazardSegments
#print axioms RenewalSymmetry.Hazard.conv_positive
#print axioms RenewalSymmetry.Hazard.interior_finite
#print axioms RenewalSymmetry.Hazard.segment_convolution
#print axioms RenewalSymmetry.Hazard.segment_smooth
#print axioms RenewalSymmetry.Hazard.regularization

-- HazardSmooth
#print axioms RenewalSymmetry.Hazard.PDF.norm_le
#print axioms RenewalSymmetry.Hazard.PDF.shift
#print axioms RenewalSymmetry.Hazard.PDF.blend_bound
#print axioms RenewalSymmetry.Hazard.PDF.translate
#print axioms RenewalSymmetry.Hazard.PDF.blend_lintegral
#print axioms RenewalSymmetry.Hazard.PDF.convolution
#print axioms RenewalSymmetry.Hazard.PDF.continuous_convolution
#print axioms RenewalSymmetry.Hazard.BoundedPDF.smooth
#print axioms RenewalSymmetry.Hazard.ContinuousPDF.mix

-- HazardStep
#print axioms RenewalSymmetry.Hazard.Reaches.probability
#print axioms RenewalSymmetry.Hazard.Reaches.positive
#print axioms RenewalSymmetry.Hazard.Reaches.moment
#print axioms RenewalSymmetry.Hazard.Reaches.ac
#print axioms RenewalSymmetry.Hazard.bounded_hazard_step
#print axioms RenewalSymmetry.Hazard.continuous_to_exponential

-- HazardSurvival
#print axioms RenewalSymmetry.Hazard.test_lt_one
#print axioms RenewalSymmetry.Hazard.ltVal_le_mass
#print axioms RenewalSymmetry.Hazard.ltVal_lt_mass
#print axioms RenewalSymmetry.Hazard.test_interval
#print axioms RenewalSymmetry.Hazard.strip_measurable
#print axioms RenewalSymmetry.Hazard.strip_point
#print axioms RenewalSymmetry.Hazard.strip_tail
#print axioms RenewalSymmetry.Hazard.ltVal_lt
#print axioms RenewalSymmetry.Hazard.real_lt
#print axioms RenewalSymmetry.Hazard.survival_transform

-- HazardTail
#print axioms RenewalSymmetry.Hazard.exp_strip
#print axioms RenewalSymmetry.Hazard.moment_tail_formula
#print axioms RenewalSymmetry.Hazard.ExpTail.moment
#print axioms RenewalSymmetry.Hazard.HasExpMoment.tail
#print axioms RenewalSymmetry.Hazard.exp_tail_iff
#print axioms RenewalSymmetry.Hazard.renewal_chain_of_tail

-- HazardTilt
#print axioms RenewalSymmetry.Hazard.tilt_mass
#print axioms RenewalSymmetry.Hazard.tilt_twice
#print axioms RenewalSymmetry.Hazard.Seed.tilt_probability
#print axioms RenewalSymmetry.Hazard.Seed.double_finite
#print axioms RenewalSymmetry.Hazard.Seed.tilt_tail
#print axioms RenewalSymmetry.Hazard.Seed.gain
#print axioms RenewalSymmetry.Hazard.tilt_interval
#print axioms RenewalSymmetry.Hazard.double_tail
#print axioms RenewalSymmetry.Hazard.Seed.eventual_surplus

-- HazardTruncate
#print axioms RenewalSymmetry.Hazard.PDF.ac
#print axioms RenewalSymmetry.Hazard.PDF.integrable
#print axioms RenewalSymmetry.Hazard.exists_pdf
#print axioms RenewalSymmetry.Hazard.PDF.domination
#print axioms RenewalSymmetry.Hazard.PDF.restrict
#print axioms RenewalSymmetry.Hazard.PDF.smul
#print axioms RenewalSymmetry.Hazard.BoundedPDF.half
#print axioms RenewalSymmetry.Hazard.nonzero_cut
#print axioms RenewalSymmetry.Hazard.truncate

-- HazardUpper
#print axioms RenewalSymmetry.Hazard.Seed.success_pdf
#print axioms RenewalSymmetry.Hazard.Seed.upper_pointwise
#print axioms RenewalSymmetry.Hazard.Seed.upper

-- LowerPatch
#print axioms RenewalSymmetry.Hazard.Patch.cont
#print axioms RenewalSymmetry.Hazard.Patch.law
#print axioms RenewalSymmetry.Hazard.Patch.bump_le
#print axioms RenewalSymmetry.Hazard.Patch.base_le
#print axioms RenewalSymmetry.Hazard.Patch.positive
#print axioms RenewalSymmetry.Hazard.Patch.grow
#print axioms RenewalSymmetry.Hazard.Patch.process
#print axioms RenewalSymmetry.Hazard.Patch.cover
#print axioms RenewalSymmetry.Hazard.Patch.dominated
#print axioms RenewalSymmetry.Hazard.compact_lower

-- Main
#print axioms RenewalSymmetry.spinka_question_12

-- MarkerBridge
#print axioms RenewalSymmetry.Marker.to_totals
#print axioms RenewalSymmetry.Marker.mark

-- MarkerCode
#print axioms RenewalSymmetry.Marker.encode_joint
#print axioms RenewalSymmetry.Marker.marginal_ac

-- MarkerCut
#print axioms RenewalSymmetry.Marker.start_meas
#print axioms RenewalSymmetry.Marker.hit_meas
#print axioms RenewalSymmetry.Marker.good_meas
#print axioms RenewalSymmetry.Marker.missed_meas
#print axioms RenewalSymmetry.Marker.found
#print axioms RenewalSymmetry.Marker.cut_meas
#print axioms RenewalSymmetry.Marker.take_meas
#print axioms RenewalSymmetry.Marker.remain_meas
#print axioms RenewalSymmetry.Marker.event_meas
#print axioms RenewalSymmetry.Marker.event_iff

-- MarkerDensity
#print axioms RenewalSymmetry.Marker.addUp_meas
#print axioms RenewalSymmetry.Marker.rest_meas
#print axioms RenewalSymmetry.Marker.first_rest
#print axioms RenewalSymmetry.Marker.combined
#print axioms RenewalSymmetry.Marker.sum_density
#print axioms RenewalSymmetry.Marker.fin_density
#print axioms RenewalSymmetry.Marker.part_meas
#print axioms RenewalSymmetry.Marker.joint_density
#print axioms RenewalSymmetry.Marker.compress
#print axioms RenewalSymmetry.Marker.duration_density

-- MarkerGlue
#print axioms RenewalSymmetry.Marker.iterate_remain
#print axioms RenewalSymmetry.Marker.read_piece
#print axioms RenewalSymmetry.Marker.pointwise
#print axioms RenewalSymmetry.Marker.stitch_records
#print axioms RenewalSymmetry.Marker.admissible_meas
#print axioms RenewalSymmetry.Marker.admissible_ae
#print axioms RenewalSymmetry.Marker.stitch_preserves
#print axioms RenewalSymmetry.Marker.edge_iff
#print axioms RenewalSymmetry.Marker.value_at
#print axioms RenewalSymmetry.Marker.at_cut
#print axioms RenewalSymmetry.Marker.between_cuts
#print axioms RenewalSymmetry.Marker.exact_boundaries

-- MarkerMass
#print axioms RenewalSymmetry.Marker.start_mass
#print axioms RenewalSymmetry.Marker.hit_mass
#print axioms RenewalSymmetry.Marker.missed_null
#print axioms RenewalSymmetry.Marker.conditioned_prob
#print axioms RenewalSymmetry.Marker.conditioned_apply
#print axioms RenewalSymmetry.Marker.partition
#print axioms RenewalSymmetry.Marker.cell
#print axioms RenewalSymmetry.Marker.first_rectangle
#print axioms RenewalSymmetry.Marker.law_prob
#print axioms RenewalSymmetry.Marker.first_fresh

-- MarkerParsing
#print axioms RenewalSymmetry.Marker.parsing
#print axioms RenewalSymmetry.Marker.relabel_law
#print axioms RenewalSymmetry.Marker.split_exists

-- MarkerReverse
#print axioms RenewalSymmetry.Marker.pieces_meas
#print axioms RenewalSymmetry.Marker.run_meas
#print axioms RenewalSymmetry.Marker.run_step
#print axioms RenewalSymmetry.Marker.run_mass
#print axioms RenewalSymmetry.Marker.stream
#print axioms RenewalSymmetry.Marker.good_turn
#print axioms RenewalSymmetry.Marker.preimage_good_turn
#print axioms RenewalSymmetry.Marker.backward_preserves

-- MarkerStreams
#print axioms RenewalSymmetry.Marker.boundary_meas
#print axioms RenewalSymmetry.Marker.boundary_mass
#print axioms RenewalSymmetry.Marker.boundary_ne
#print axioms RenewalSymmetry.Marker.sides_independent
#print axioms RenewalSymmetry.Marker.left_stream
#print axioms RenewalSymmetry.Marker.independent_streams
#print axioms RenewalSymmetry.Marker.records_iid

-- PalmAgreement
#print axioms RenewalSymmetry.Palm.Line.Agree.symm
#print axioms RenewalSymmetry.Palm.Line.Agree.down
#print axioms RenewalSymmetry.Palm.Line.point_strict
#print axioms RenewalSymmetry.Palm.Line.mid_strict
#print axioms RenewalSymmetry.Palm.Line.mid_inside
#print axioms RenewalSymmetry.Palm.Line.zero_interval
#print axioms RenewalSymmetry.Palm.Line.point_step

-- PalmAnchorMeas
#print axioms RenewalSymmetry.Palm.Config.near_meas
#print axioms RenewalSymmetry.Palm.Config.nearCode_meas
#print axioms RenewalSymmetry.Palm.Config.anchored_meas
#print axioms RenewalSymmetry.Palm.Config.both_meas
#print axioms RenewalSymmetry.Palm.Config.symmetric_meas
#print axioms RenewalSymmetry.Palm.Config.anchored_correct
#print axioms RenewalSymmetry.Palm.Config.symmetric_correct

-- PalmAnchorRadius
#print axioms RenewalSymmetry.Palm.Config.covers_meas
#print axioms RenewalSymmetry.Palm.Config.covers_exists
#print axioms RenewalSymmetry.Palm.Config.same.move
#print axioms RenewalSymmetry.Palm.Config.same.mirror
#print axioms RenewalSymmetry.Palm.Config.same.near_one
#print axioms RenewalSymmetry.Palm.Config.covers.determine

-- PalmAnchors
#print axioms RenewalSymmetry.Palm.Config.near_bound
#print axioms RenewalSymmetry.Palm.Config.exists_near
#print axioms RenewalSymmetry.Palm.Config.nearCode_finite
#print axioms RenewalSymmetry.Palm.Config.move_add
#print axioms RenewalSymmetry.Palm.Config.mirror_move
#print axioms RenewalSymmetry.Palm.Config.mirror_mirror
#print axioms RenewalSymmetry.Palm.Config.near_move
#print axioms RenewalSymmetry.Palm.Config.anchored_move
#print axioms RenewalSymmetry.Palm.Config.symmetric_move
#print axioms RenewalSymmetry.Palm.Config.symmetric_mirror
#print axioms RenewalSymmetry.Palm.Config.symmetric_commutes

-- PalmBlocks
#print axioms RenewalSymmetry.Palm.Line.Block.symm
#print axioms RenewalSymmetry.Palm.Line.Block.mid_eq
#print axioms RenewalSymmetry.Palm.Line.Agree.point_exists
#print axioms RenewalSymmetry.Palm.Line.Agree.zero
#print axioms RenewalSymmetry.Palm.Line.Agree.succ
#print axioms RenewalSymmetry.Palm.Line.Agree.pred
#print axioms RenewalSymmetry.Palm.Line.Agree.block
#print axioms RenewalSymmetry.Palm.Line.Block.one_side
#print axioms RenewalSymmetry.Palm.Line.agree_of_block

-- PalmBridge
#print axioms RenewalSymmetry.Palm.LocalOn.of_certificates
#print axioms RenewalSymmetry.Palm.On.comp

-- PalmCampbell
#print axioms RenewalSymmetry.Palm.Points.root_meas
#print axioms RenewalSymmetry.Palm.Points.shift_const
#print axioms RenewalSymmetry.Palm.Points.gate_meas
#print axioms RenewalSymmetry.Palm.Points.gate_integral
#print axioms RenewalSymmetry.Palm.Points.raw_integral
#print axioms RenewalSymmetry.Palm.Points.campbell
#print axioms RenewalSymmetry.Palm.Points.typical_probability
#print axioms RenewalSymmetry.Palm.Points.raw_eq

-- PalmCloud
#print axioms RenewalSymmetry.Palm.Packet.pts_empty
#print axioms RenewalSymmetry.Palm.Packet.card_empty
#print axioms RenewalSymmetry.Palm.Packet.mem_sample
#print axioms RenewalSymmetry.Palm.Packet.measurable_count
#print axioms RenewalSymmetry.Palm.Packet.measurable_card
#print axioms RenewalSymmetry.Palm.Packet.measurable_injective
#print axioms RenewalSymmetry.Palm.Packet.count_sample
#print axioms RenewalSymmetry.Palm.Packet.measurable_sample
#print axioms RenewalSymmetry.Palm.Packet.enum_inj
#print axioms RenewalSymmetry.Palm.Packet.enum_sample
#print axioms RenewalSymmetry.Palm.Packet.strict_enum
#print axioms RenewalSymmetry.Palm.Packet.enum_test
#print axioms RenewalSymmetry.Palm.Packet.measurable_enum
#print axioms RenewalSymmetry.Palm.Packet.measurable_on_classes
#print axioms RenewalSymmetry.Palm.Packet.finitePack_class
#print axioms RenewalSymmetry.Palm.Packet.measurable_finitePack
#print axioms RenewalSymmetry.Palm.Packet.measurable_finiteUnpack
#print axioms RenewalSymmetry.Palm.Packet.left_finitePack

-- PalmCompletion
#print axioms RenewalSymmetry.Palm.Completion.radius_meas
#print axioms RenewalSymmetry.Palm.Completion.assemble_local
#print axioms RenewalSymmetry.Palm.Completion.extend

-- PalmConfig
#print axioms RenewalSymmetry.Palm.Config.ringNo_meas
#print axioms RenewalSymmetry.Palm.Config.ringNo_le
#print axioms RenewalSymmetry.Palm.Config.mem_shell
#print axioms RenewalSymmetry.Palm.Config.meas_iff
#print axioms RenewalSymmetry.Palm.Config.shell_meas
#print axioms RenewalSymmetry.Palm.Config.shell_assemble
#print axioms RenewalSymmetry.Palm.Config.assemble_meas
#print axioms RenewalSymmetry.Palm.Config.recover
#print axioms RenewalSymmetry.Palm.Config.same_shell
#print axioms RenewalSymmetry.Palm.Config.observeWindow_meas
#print axioms RenewalSymmetry.Palm.Config.same_iff_read
#print axioms RenewalSymmetry.Palm.Config.down

-- PalmCoordinates
#print axioms RenewalSymmetry.Palm.Line.roll_zero
#print axioms RenewalSymmetry.Palm.Line.roll_add
#print axioms RenewalSymmetry.Palm.Line.roll_neg
#print axioms RenewalSymmetry.Palm.Line.pos_zero
#print axioms RenewalSymmetry.Palm.Line.pos_succ
#print axioms RenewalSymmetry.Palm.Line.pos_pred
#print axioms RenewalSymmetry.Palm.Line.pos_one
#print axioms RenewalSymmetry.Palm.Line.pos_roll
#print axioms RenewalSymmetry.Palm.Line.Good.mono
#print axioms RenewalSymmetry.Palm.Line.Good.roll
#print axioms RenewalSymmetry.Palm.Line.interval_unique
#print axioms RenewalSymmetry.Palm.Line.Good.tile
#print axioms RenewalSymmetry.Palm.Line.Good.finite
#print axioms RenewalSymmetry.Palm.Line.roll_meas
#print axioms RenewalSymmetry.Palm.Line.roof_meas
#print axioms RenewalSymmetry.Palm.Line.pos_meas
#print axioms RenewalSymmetry.Palm.Line.point_meas

-- PalmEdges
#print axioms RenewalSymmetry.Palm.Line.edge_strict
#print axioms RenewalSymmetry.Palm.Line.edge_point
#print axioms RenewalSymmetry.Palm.Line.edge_step
#print axioms RenewalSymmetry.Palm.Line.edge_record
#print axioms RenewalSymmetry.Palm.Line.edge_root
#print axioms RenewalSymmetry.Palm.Line.edge_test
#print axioms RenewalSymmetry.Palm.Line.piece_equal
#print axioms RenewalSymmetry.Palm.Line.align
#print axioms RenewalSymmetry.Palm.Line.compress_block

-- PalmEnumeration
#print axioms RenewalSymmetry.Palm.Config.coord_meas
#print axioms RenewalSymmetry.Palm.Config.atSlot_meas
#print axioms RenewalSymmetry.Palm.Config.atSlot_spec
#print axioms RenewalSymmetry.Palm.Config.slots
#print axioms RenewalSymmetry.Palm.Config.mem_meas
#print axioms RenewalSymmetry.Palm.Config.exists_meas
#print axioms RenewalSymmetry.Palm.Config.cloud_meas_of_cover
#print axioms RenewalSymmetry.Palm.Config.meas_of_cover

-- PalmEscape
#print axioms RenewalSymmetry.Palm.Line.escapes
#print axioms RenewalSymmetry.Palm.Line.good_ae

-- PalmExact
#print axioms RenewalSymmetry.Palm.Config.regular_nonempty
#print axioms RenewalSymmetry.Palm.Config.Lift.anchor_determines
#print axioms RenewalSymmetry.Palm.Config.Lift.commute_on
#print axioms RenewalSymmetry.Palm.Config.Lift.symRadius_meas
#print axioms RenewalSymmetry.Palm.Config.realize_exact

-- PalmExpansion
#print axioms RenewalSymmetry.Palm.Line.Legal.good
#print axioms RenewalSymmetry.Palm.Line.admitted_valid
#print axioms RenewalSymmetry.Palm.Line.expand_valid
#print axioms RenewalSymmetry.Palm.Line.ExactCuts.roll
#print axioms RenewalSymmetry.Palm.Line.Legal.roll
#print axioms RenewalSymmetry.Palm.Line.offset_rev
#print axioms RenewalSymmetry.Palm.Line.stitch_rev
#print axioms RenewalSymmetry.Palm.Line.ExactCuts.rev
#print axioms RenewalSymmetry.Palm.Line.Legal.rev
#print axioms RenewalSymmetry.Palm.Line.admitted_center
#print axioms RenewalSymmetry.Palm.Line.admitted_stable
#print axioms RenewalSymmetry.Palm.Line.expand_change
#print axioms RenewalSymmetry.Palm.Line.expand_moves
#print axioms RenewalSymmetry.Palm.Line.expand_flips
#print axioms RenewalSymmetry.Palm.Line.ExactCuts.reach_eq

-- PalmExpansionLaw
#print axioms RenewalSymmetry.Palm.Line.good_meas
#print axioms RenewalSymmetry.Palm.Line.valid_meas
#print axioms RenewalSymmetry.Palm.Line.cuts_meas
#print axioms RenewalSymmetry.Palm.Line.admitted_meas
#print axioms RenewalSymmetry.Palm.Line.expand_meas
#print axioms RenewalSymmetry.Palm.Line.Parsing.legal
#print axioms RenewalSymmetry.Palm.Line.Parsing.full
#print axioms RenewalSymmetry.Palm.Line.Parsing.expand_mp
#print axioms RenewalSymmetry.Palm.Line.Parsing.mean_duration
#print axioms RenewalSymmetry.Palm.Line.Parsing.positive_duration

-- PalmFlow
#print axioms RenewalSymmetry.Palm.pick_eq
#print axioms RenewalSymmetry.Palm.pick_meas
#print axioms RenewalSymmetry.Palm.Line.index_eq
#print axioms RenewalSymmetry.Palm.Line.index_hit
#print axioms RenewalSymmetry.Palm.Line.center_valid
#print axioms RenewalSymmetry.Palm.Line.center_id
#print axioms RenewalSymmetry.Palm.Line.change_add
#print axioms RenewalSymmetry.Palm.Line.center_change
#print axioms RenewalSymmetry.Palm.Line.translate_center
#print axioms RenewalSymmetry.Palm.Line.translate_add
#print axioms RenewalSymmetry.Palm.Line.translate_point
#print axioms RenewalSymmetry.Palm.Line.shift_indices
#print axioms RenewalSymmetry.Palm.Line.index_meas
#print axioms RenewalSymmetry.Palm.Line.center_meas
#print axioms RenewalSymmetry.Palm.Line.equivariant

-- PalmIndependence
#print axioms RenewalSymmetry.Palm.Line.cylinder_indep
#print axioms RenewalSymmetry.Palm.Line.approx
#print axioms RenewalSymmetry.Palm.Line.overlap
#print axioms RenewalSymmetry.Palm.Line.iid_spans

-- PalmInjective
#print axioms RenewalSymmetry.Palm.On.bridge_of_injective
#print axioms RenewalSymmetry.Palm.Line.expand_inj

-- PalmInversion
#print axioms RenewalSymmetry.Palm.strip_meas
#print axioms RenewalSymmetry.Palm.fill_meas
#print axioms RenewalSymmetry.Palm.fill_one
#print axioms RenewalSymmetry.Palm.Points.change_reference
#print axioms RenewalSymmetry.Palm.Points.inversion_raw
#print axioms RenewalSymmetry.Palm.Points.mean_selected
#print axioms RenewalSymmetry.Palm.Points.inversion

-- PalmLift
#print axioms RenewalSymmetry.Palm.Config.regular_meas
#print axioms RenewalSymmetry.Palm.Config.regular_full
#print axioms RenewalSymmetry.Palm.Config.regular_stable
#print axioms RenewalSymmetry.Palm.Config.lift_exists

-- PalmObserve
#print axioms RenewalSymmetry.Palm.Config.mem_observe
#print axioms RenewalSymmetry.Palm.Config.observe_count
#print axioms RenewalSymmetry.Palm.Config.observe_meas
#print axioms RenewalSymmetry.Palm.Config.move_valid
#print axioms RenewalSymmetry.Palm.Config.mirror_valid
#print axioms RenewalSymmetry.Palm.Config.observe_move
#print axioms RenewalSymmetry.Palm.Config.observe_mirror

-- PalmParsingBridge
#print axioms RenewalSymmetry.Palm.Line.expand_local
#print axioms RenewalSymmetry.Palm.Line.edge_meas
#print axioms RenewalSymmetry.Palm.Line.compress_local
#print axioms RenewalSymmetry.Palm.Line.expand_on
#print axioms RenewalSymmetry.Palm.Line.parsing_bridge

-- PalmRadii
#print axioms RenewalSymmetry.Palm.Line.radius_bounds
#print axioms RenewalSymmetry.Palm.Line.handles_window
#print axioms RenewalSymmetry.Palm.Line.left_meas
#print axioms RenewalSymmetry.Palm.Line.right_meas
#print axioms RenewalSymmetry.Palm.Line.radius_meas

-- PalmReader
#print axioms RenewalSymmetry.Palm.Completion.available
#print axioms RenewalSymmetry.Palm.Completion.first_le
#print axioms RenewalSymmetry.Palm.Completion.first_pass
#print axioms RenewalSymmetry.Palm.Completion.first_eq
#print axioms RenewalSymmetry.Palm.Completion.succeeds_meas
#print axioms RenewalSymmetry.Palm.Completion.first_meas
#print axioms RenewalSymmetry.Palm.Completion.reader

-- PalmRealize
#print axioms RenewalSymmetry.Palm.Config.lift_mp
#print axioms RenewalSymmetry.Palm.Config.lift_inv
#print axioms RenewalSymmetry.Palm.Config.domain_meas
#print axioms RenewalSymmetry.Palm.Config.domain_full
#print axioms RenewalSymmetry.Palm.Config.lift_local
#print axioms RenewalSymmetry.Palm.Config.lift_moves
#print axioms RenewalSymmetry.Palm.Config.lift_flips
#print axioms RenewalSymmetry.Palm.Config.lift_commutes
#print axioms RenewalSymmetry.Palm.Config.lift_iso
#print axioms RenewalSymmetry.Palm.Config.realize

-- PalmRebase
#print axioms RenewalSymmetry.Palm.Line.pointed_ae
#print axioms RenewalSymmetry.Palm.Line.pointed_mem
#print axioms RenewalSymmetry.Palm.Line.pointed_probability
#print axioms RenewalSymmetry.Palm.Line.reference_intensity
#print axioms RenewalSymmetry.Palm.Line.reference_palm
#print axioms RenewalSymmetry.Palm.Line.mean_reach
#print axioms RenewalSymmetry.Palm.Line.rebase_mp

-- PalmReference
#print axioms RenewalSymmetry.Palm.Line.successor_eq
#print axioms RenewalSymmetry.Palm.Line.Spans.roll
#print axioms RenewalSymmetry.Palm.Line.Spans.next
#print axioms RenewalSymmetry.Palm.Line.reach_pos
#print axioms RenewalSymmetry.Palm.Line.Spans.follow
#print axioms RenewalSymmetry.Palm.Line.tiles_selected
#print axioms RenewalSymmetry.Palm.Line.successor_meas
#print axioms RenewalSymmetry.Palm.Line.reach_meas
#print axioms RenewalSymmetry.Palm.Line.trigger_meas
#print axioms RenewalSymmetry.Palm.Line.covers_renewal

-- PalmRenewal
#print axioms RenewalSymmetry.Palm.Line.iid_reindex
#print axioms RenewalSymmetry.Palm.Line.iid_invariant
#print axioms RenewalSymmetry.Palm.Line.iid_eval
#print axioms RenewalSymmetry.Palm.Line.iid_map
#print axioms RenewalSymmetry.Palm.Line.iid_roof
#print axioms RenewalSymmetry.Palm.Line.iid_mean
#print axioms RenewalSymmetry.Palm.Line.renewal_probability
#print axioms RenewalSymmetry.Palm.Line.renewal_stationary
#print axioms RenewalSymmetry.Palm.Line.renewal_valid
#print axioms RenewalSymmetry.Palm.Line.renewal_equivariant
#print axioms RenewalSymmetry.Palm.Line.renewal_palm

-- PalmReverse
#print axioms RenewalSymmetry.Palm.Line.rev_roll
#print axioms RenewalSymmetry.Palm.Line.rev_twice
#print axioms RenewalSymmetry.Palm.Line.turn_twice
#print axioms RenewalSymmetry.Palm.Line.pos_rev
#print axioms RenewalSymmetry.Palm.Line.Good.rev
#print axioms RenewalSymmetry.Palm.Line.turn_change
#print axioms RenewalSymmetry.Palm.Line.reflect_center
#print axioms RenewalSymmetry.Palm.Line.reflect_valid
#print axioms RenewalSymmetry.Palm.Line.reflect_twice
#print axioms RenewalSymmetry.Palm.Line.reflect_translate
#print axioms RenewalSymmetry.Palm.Line.reflect_point
#print axioms RenewalSymmetry.Palm.Line.rev_meas
#print axioms RenewalSymmetry.Palm.Line.reflect_meas
#print axioms RenewalSymmetry.Palm.Line.reflect_mp
#print axioms RenewalSymmetry.Palm.Line.iid_rev
#print axioms RenewalSymmetry.Palm.Line.renewal_reflection

-- PalmSeparation
#print axioms RenewalSymmetry.Palm.Completion.separate
#print axioms RenewalSymmetry.Palm.Completion.factor
#print axioms RenewalSymmetry.Palm.Completion.certify

-- PalmStationary
#print axioms RenewalSymmetry.Palm.Config.move_joint
#print axioms RenewalSymmetry.Palm.Config.move_meas
#print axioms RenewalSymmetry.Palm.Config.mirror_meas
#print axioms RenewalSymmetry.Palm.Config.finite_Ioc
#print axioms RenewalSymmetry.Palm.Config.mem_window
#print axioms RenewalSymmetry.Palm.Config.window_meas
#print axioms RenewalSymmetry.Palm.Config.probability
#print axioms RenewalSymmetry.Palm.Config.stationary
#print axioms RenewalSymmetry.Palm.Config.reflection

-- PalmSubblocks
#print axioms RenewalSymmetry.Palm.Line.pos_on
#print axioms RenewalSymmetry.Palm.Line.offset_on
#print axioms RenewalSymmetry.Palm.Line.stitch_on
#print axioms RenewalSymmetry.Palm.Line.expand_block

-- PalmSuspension
#print axioms RenewalSymmetry.Palm.fiber_meas
#print axioms RenewalSymmetry.Palm.suspend_integral
#print axioms RenewalSymmetry.Palm.suspend_probability
#print axioms RenewalSymmetry.Palm.suspend_ae
#print axioms RenewalSymmetry.Palm.mean_of_mp
#print axioms RenewalSymmetry.Palm.suspend_map
#print axioms RenewalSymmetry.Palm.carry
#print axioms RenewalSymmetry.Palm.Points.realize_meas
#print axioms RenewalSymmetry.Palm.Points.realize_selected
#print axioms RenewalSymmetry.Palm.Points.pushforward

-- PalmTiles
#print axioms RenewalSymmetry.Palm.Line.change_strip
#print axioms RenewalSymmetry.Palm.Line.sum_cut
#print axioms RenewalSymmetry.Palm.Line.change_mp
#print axioms RenewalSymmetry.Palm.Line.unfold_integral
#print axioms RenewalSymmetry.Palm.Line.center_preserving
#print axioms RenewalSymmetry.Palm.Line.stationary
#print axioms RenewalSymmetry.Palm.Line.valid_ae

-- PalmTypical
#print axioms RenewalSymmetry.Palm.Line.rootState_meas
#print axioms RenewalSymmetry.Palm.Line.mean_ne_zero
#print axioms RenewalSymmetry.Palm.Line.raw_law
#print axioms RenewalSymmetry.Palm.Line.intensity_law
#print axioms RenewalSymmetry.Palm.Line.typical_law
#print axioms RenewalSymmetry.Palm.Line.root_mp

-- PalmVisibility
#print axioms RenewalSymmetry.Palm.Config.same_of_agree
#print axioms RenewalSymmetry.Palm.Config.same.points
#print axioms RenewalSymmetry.Palm.Config.same.symm
#print axioms RenewalSymmetry.Palm.Config.same.neighbors
#print axioms RenewalSymmetry.Palm.Config.same.mids
#print axioms RenewalSymmetry.Palm.Config.readRadius_meas
#print axioms RenewalSymmetry.Palm.Config.agree_of_same
#print axioms RenewalSymmetry.Palm.Config.observe_inj

-- PalmWindows
#print axioms RenewalSymmetry.Palm.View.sees_coe
#print axioms RenewalSymmetry.Palm.View.sees_top
#print axioms RenewalSymmetry.Palm.Windows.extend_meas
#print axioms RenewalSymmetry.Palm.Windows.determines_extended
#print axioms RenewalSymmetry.Palm.Windows.compose
#print axioms RenewalSymmetry.Palm.Local.comp
#print axioms RenewalSymmetry.Palm.Commutes.comp
#print axioms RenewalSymmetry.Palm.Iso.Exact.symm
#print axioms RenewalSymmetry.Palm.Iso.Exact.trans

-- PoissonBase
#print axioms RenewalSymmetry.Poisson.running_meas
#print axioms RenewalSymmetry.Poisson.arrival_meas
#print axioms RenewalSymmetry.Poisson.product_meas
#print axioms RenewalSymmetry.Poisson.pg_meas
#print axioms RenewalSymmetry.Poisson.product_nonneg
#print axioms RenewalSymmetry.Poisson.product_anti
#print axioms RenewalSymmetry.Poisson.product_le
#print axioms RenewalSymmetry.Poisson.product_limit
#print axioms RenewalSymmetry.Poisson.pg_bounds

-- PoissonCountPGF
#print axioms RenewalSymmetry.Poisson.test_meas
#print axioms RenewalSymmetry.Poisson.test_bounds
#print axioms RenewalSymmetry.Poisson.test_weight
#print axioms RenewalSymmetry.Poisson.test_complement
#print axioms RenewalSymmetry.Poisson.test_integral
#print axioms RenewalSymmetry.Poisson.joint_pgf
#print axioms RenewalSymmetry.Poisson.exponential_counts

-- PoissonCounts
#print axioms RenewalSymmetry.Poisson.back_meas
#print axioms RenewalSymmetry.Poisson.back_size
#print axioms RenewalSymmetry.Poisson.back_subset
#print axioms RenewalSymmetry.Poisson.window_count
#print axioms RenewalSymmetry.Poisson.enclose
#print axioms RenewalSymmetry.Poisson.countIn_meas

-- PoissonEscape
#print axioms RenewalSymmetry.Poisson.head_tail
#print axioms RenewalSymmetry.Poisson.running_succ
#print axioms RenewalSymmetry.Poisson.arrival_succ
#print axioms RenewalSymmetry.Poisson.arrival_zero
#print axioms RenewalSymmetry.Poisson.eventually_large
#print axioms RenewalSymmetry.Poisson.escape

-- PoissonFuture
#print axioms RenewalSymmetry.Poisson.future_tail
#print axioms RenewalSymmetry.Poisson.future_bounds
#print axioms RenewalSymmetry.Poisson.missed_integral
#print axioms RenewalSymmetry.Poisson.future_meas
#print axioms RenewalSymmetry.Poisson.future_shift

-- PoissonIterate
#print axioms RenewalSymmetry.Poisson.weighted_meas
#print axioms RenewalSymmetry.Poisson.weighted_bounds
#print axioms RenewalSymmetry.Poisson.weighted_succ
#print axioms RenewalSymmetry.Poisson.weighted_expectation

-- PoissonPGFL
#print axioms RenewalSymmetry.Poisson.weighted_limit
#print axioms RenewalSymmetry.Poisson.pgfl

-- PoissonPrimitive
#print axioms RenewalSymmetry.Poisson.bounded_integral
#print axioms RenewalSymmetry.Poisson.integral_primitive

-- PoissonStep
#print axioms RenewalSymmetry.Poisson.bounded_meas_integrable
#print axioms RenewalSymmetry.Poisson.bounded_mul
#print axioms RenewalSymmetry.Poisson.at_horizon
#print axioms RenewalSymmetry.Poisson.renewal_step

-- Reflection
#print axioms RenewalSymmetry.renewal_isomorphism
#print axioms RenewalSymmetry.reflection_isomorphism

-- Reweighted
#print axioms RenewalSymmetry.submeasure_bound
#print axioms RenewalSymmetry.reweight_transform
#print axioms RenewalSymmetry.law_bounds
#print axioms RenewalSymmetry.test_meas
#print axioms RenewalSymmetry.test_add
#print axioms RenewalSymmetry.ltVal_conv
#print axioms RenewalSymmetry.term_values
#print axioms RenewalSymmetry.law_values
#print axioms RenewalSymmetry.equal_ratios
#print axioms RenewalSymmetry.probability

-- SegmentBase
#print axioms RenewalSymmetry.Segment.good_meas
#print axioms RenewalSymmetry.Segment.mk_meas

-- SegmentCoordinates
#print axioms RenewalSymmetry.Segment.offset_pred
#print axioms RenewalSymmetry.Segment.offset_roll
#print axioms RenewalSymmetry.Segment.stitch_roll
#print axioms RenewalSymmetry.Segment.pos_interval
#print axioms RenewalSymmetry.Segment.pos_block
#print axioms RenewalSymmetry.Segment.stitch_pos
#print axioms RenewalSymmetry.Segment.records_pos
#print axioms RenewalSymmetry.Segment.records_roll
#print axioms RenewalSymmetry.Segment.stitch_reflection

-- SegmentCover
#print axioms RenewalSymmetry.Segment.admissible_meas
#print axioms RenewalSymmetry.Segment.admissible_ae
#print axioms RenewalSymmetry.Segment.records_admissible
#print axioms RenewalSymmetry.Segment.start_edge
#print axioms RenewalSymmetry.Segment.no_internal
#print axioms RenewalSymmetry.Segment.exact_boundaries

-- SegmentInverse
#print axioms RenewalSymmetry.Segment.eq_iff_get
#print axioms RenewalSymmetry.Segment.piece_eq_event
#print axioms RenewalSymmetry.Segment.stitch_preserves
#print axioms RenewalSymmetry.Segment.records_stitch

-- SegmentMass
#print axioms RenewalSymmetry.Segment.Colors.swap
#print axioms RenewalSymmetry.Segment.start_mass
#print axioms RenewalSymmetry.Segment.hit_mass
#print axioms RenewalSymmetry.Segment.missed_null
#print axioms RenewalSymmetry.Segment.conditioned_prob
#print axioms RenewalSymmetry.Segment.conditioned_apply

-- SegmentOffsets
#print axioms RenewalSymmetry.Segment.acc_step
#print axioms RenewalSymmetry.Segment.acc_ge
#print axioms RenewalSymmetry.Segment.offset_zero
#print axioms RenewalSymmetry.Segment.offset_step
#print axioms RenewalSymmetry.Segment.offset_mono
#print axioms RenewalSymmetry.Segment.cover
#print axioms RenewalSymmetry.Segment.iterate_remain
#print axioms RenewalSymmetry.Segment.read_piece
#print axioms RenewalSymmetry.Segment.pointwise

-- SegmentPalm
#print axioms RenewalSymmetry.Segment.edge_iff
#print axioms RenewalSymmetry.Segment.next_boundary
#print axioms RenewalSymmetry.Segment.reach_duration
#print axioms RenewalSymmetry.Segment.palm_pointed
#print axioms RenewalSymmetry.Segment.pointed_iid
#print axioms RenewalSymmetry.Segment.pointed_roof

-- SegmentParsing
#print axioms RenewalSymmetry.Segment.exact_stitch
#print axioms RenewalSymmetry.Segment.parsing

-- SegmentProduct
#print axioms RenewalSymmetry.Segment.partition
#print axioms RenewalSymmetry.Segment.cell
#print axioms RenewalSymmetry.Segment.first_rectangle
#print axioms RenewalSymmetry.Segment.law_prob
#print axioms RenewalSymmetry.Segment.first_fresh

-- SegmentRecords
#print axioms RenewalSymmetry.Segment.left_stream
#print axioms RenewalSymmetry.Segment.independent_streams
#print axioms RenewalSymmetry.Segment.records_iid
#print axioms RenewalSymmetry.Segment.joint_mass

-- SegmentReflect
#print axioms RenewalSymmetry.Segment.hit_flip
#print axioms RenewalSymmetry.Segment.cut_flip
#print axioms RenewalSymmetry.Segment.iterate_flip
#print axioms RenewalSymmetry.Segment.pieces_flip
#print axioms RenewalSymmetry.Segment.halves_mirror
#print axioms RenewalSymmetry.Segment.records_reflection

-- SegmentReverse
#print axioms RenewalSymmetry.Segment.turn_twice
#print axioms RenewalSymmetry.Segment.backward_twice
#print axioms RenewalSymmetry.Segment.turn_meas
#print axioms RenewalSymmetry.Segment.sigma_meas
#print axioms RenewalSymmetry.Segment.backward_meas
#print axioms RenewalSymmetry.Segment.good_turn
#print axioms RenewalSymmetry.Segment.preimage_good_turn
#print axioms RenewalSymmetry.Segment.turn_preserves
#print axioms RenewalSymmetry.Segment.backward_preserves

-- SegmentSides
#print axioms RenewalSymmetry.Segment.combine_halves
#print axioms RenewalSymmetry.Segment.halves_meas
#print axioms RenewalSymmetry.Segment.combine_meas
#print axioms RenewalSymmetry.Segment.halves_iid
#print axioms RenewalSymmetry.Segment.combine_iid
#print axioms RenewalSymmetry.Segment.boundary_meas
#print axioms RenewalSymmetry.Segment.boundary_mass
#print axioms RenewalSymmetry.Segment.palm_prob
#print axioms RenewalSymmetry.Segment.sides_independent

-- SegmentSplit
#print axioms RenewalSymmetry.Segment.two_maps
#print axioms RenewalSymmetry.Segment.front_meas
#print axioms RenewalSymmetry.Segment.drop_meas
#print axioms RenewalSymmetry.Segment.split
#print axioms RenewalSymmetry.Segment.product

-- SegmentStitch
#print axioms RenewalSymmetry.Segment.which_spec
#print axioms RenewalSymmetry.Segment.which_iff
#print axioms RenewalSymmetry.Segment.get_val
#print axioms RenewalSymmetry.Segment.stitch_point
#print axioms RenewalSymmetry.Segment.stitch_records
#print axioms RenewalSymmetry.Segment.get_meas
#print axioms RenewalSymmetry.Segment.size_meas
#print axioms RenewalSymmetry.Segment.accumulated_meas
#print axioms RenewalSymmetry.Segment.offset_meas
#print axioms RenewalSymmetry.Segment.which_meas
#print axioms RenewalSymmetry.Segment.stitch_meas

-- SegmentStop
#print axioms RenewalSymmetry.Segment.start_meas
#print axioms RenewalSymmetry.Segment.hit_meas
#print axioms RenewalSymmetry.Segment.missed_meas
#print axioms RenewalSymmetry.Segment.found
#print axioms RenewalSymmetry.Segment.cut_meas
#print axioms RenewalSymmetry.Segment.select_meas
#print axioms RenewalSymmetry.Segment.take_meas
#print axioms RenewalSymmetry.Segment.remain_meas
#print axioms RenewalSymmetry.Segment.event_meas
#print axioms RenewalSymmetry.Segment.event_iff

-- SegmentStream
#print axioms RenewalSymmetry.Segment.pieces_meas
#print axioms RenewalSymmetry.Segment.run_meas
#print axioms RenewalSymmetry.Segment.run_step
#print axioms RenewalSymmetry.Segment.run_mass
#print axioms RenewalSymmetry.Segment.stream

-- SegmentSymmetry
#print axioms RenewalSymmetry.Segment.relabel_meas
#print axioms RenewalSymmetry.Segment.preimage_relabel
#print axioms RenewalSymmetry.Segment.relabel_law
#print axioms RenewalSymmetry.Segment.reflection_law
#print axioms RenewalSymmetry.Segment.reflected_involutive
#print axioms RenewalSymmetry.Segment.duration_meas
#print axioms RenewalSymmetry.Segment.duration_reflected

-- SegmentValid
#print axioms RenewalSymmetry.Segment.event_at
#print axioms RenewalSymmetry.Segment.unilateral
#print axioms RenewalSymmetry.Segment.follow_right
#print axioms RenewalSymmetry.Segment.follow_left
#print axioms RenewalSymmetry.Segment.records_stitch_of_good

-- ThreeColours
#print axioms RenewalSymmetry.Arrows.tag_meas
#print axioms RenewalSymmetry.Arrows.flip_meas
#print axioms RenewalSymmetry.Arrows.side_meas
#print axioms RenewalSymmetry.Arrows.marginal_tag
#print axioms RenewalSymmetry.Arrows.halves
#print axioms RenewalSymmetry.Arrows.marginal
#print axioms RenewalSymmetry.Arrows.draw_prob
#print axioms RenewalSymmetry.Arrows.one_tag
#print axioms RenewalSymmetry.Arrows.decorated
#print axioms RenewalSymmetry.Arrows.flip_tag
#print axioms RenewalSymmetry.Arrows.flip_draw
#print axioms RenewalSymmetry.Arrows.flip_left
#print axioms RenewalSymmetry.Arrows.flip_right
#print axioms RenewalSymmetry.Arrows.lengths_reflect
#print axioms RenewalSymmetry.Arrows.gapLaw_prob
#print axioms RenewalSymmetry.Arrows.lengths_law
#print axioms RenewalSymmetry.Arrows.seq_eq
#print axioms RenewalSymmetry.Arrows.coarsening
#print axioms RenewalSymmetry.Arrows.coarsen_with_exponential

-- TransformUnique
#print axioms RenewalSymmetry.Laplace.compact_integral_cont
#print axioms RenewalSymmetry.Laplace.moment_ext
#print axioms RenewalSymmetry.Laplace.compactify_meas
#print axioms RenewalSymmetry.Laplace.undo_compact
#print axioms RenewalSymmetry.Laplace.compact_moment
#print axioms RenewalSymmetry.Laplace.right_zero
#print axioms RenewalSymmetry.ltVal_ext

-- TwoArrows
#print axioms RenewalSymmetry.init
#print axioms RenewalSymmetry.step
#print axioms RenewalSymmetry.bounds
#print axioms RenewalSymmetry.sums
#print axioms RenewalSymmetry.rest_eq
#print axioms RenewalSymmetry.block_renewal
#print axioms RenewalSymmetry.skeleton_ratio
#print axioms RenewalSymmetry.same_skeleton
#print axioms RenewalSymmetry.measure_bridge

-- Unmarked
#print axioms RenewalSymmetry.unmarked_bridge
#print axioms RenewalSymmetry.unmarked_exponential
