import Kk.IndependentSmallCoverSearch
import Kk.IndependentSmallCertificate
import Kk.IndependentSmallAgeDictionary
import Kk.IndependentSmallTransitionDictionary
import Kk.IndependentSmallPrivateSplit
import Kk.IndependentSmallCompatibleSplit
import Kk.IndependentSmallSplitChronology
import Kk.IndependentSmallOrderedSplit
import Kk.IndependentSmallCheckpoint
import Kk.IndependentSmallCheckpointTransitions
import Kk.IndependentSmallTerminalFront
import Kk.IndependentSmallTerminalCompletion

#print axioms Kk.independentSmallClip_strict
#print axioms Kk.independentSmall_lower_below_clip
#print axioms Kk.independentSmall_cover_iff_maximal_clip
#print axioms Kk.IndependentSmall.nil_mem_histories
#print axioms Kk.IndependentSmall.cons_mem_histories
#print axioms Kk.IndependentSmall.mem_histories_iff
#print axioms Kk.IndependentSmall.countFuel_eq_card
#print axioms Kk.IndependentSmall.measure_pos_of_not_terminal
#print axioms Kk.IndependentSmall.countFuel_eq_lookup
#print axioms Kk.IndependentSmall.accepts_length_le_measure
#print axioms Kk.IndependentSmall.mem_histories_measure_iff
#print axioms Kk.IndependentSmall.history_card_eq_lookup
#print axioms Kk.IndependentSmall.tripleCertificate_good
#print axioms Kk.IndependentSmall.initial1_in_certificate
#print axioms Kk.IndependentSmall.initial2_in_certificate
#print axioms Kk.IndependentSmall.initial3_in_certificate
#print axioms Kk.IndependentSmall.independent1_history_card
#print axioms Kk.IndependentSmall.independent2_history_card
#print axioms Kk.IndependentSmall.independent3_history_card
#print axioms Kk.IndependentSmall.independent3_split_subtotals
#print axioms Kk.IndependentSmall.independent2_split_subtotals

#check @Kk.IndependentSmall.supportMask_image
#print axioms Kk.IndependentSmall.supportMask_image
#check @Kk.IndependentSmall.supportMask_injective
#print axioms Kk.IndependentSmall.supportMask_injective
#check @Kk.IndependentSmall.encodeWeight_image
#print axioms Kk.IndependentSmall.encodeWeight_image
#check @Kk.IndependentSmall.mass_encodeWeight
#print axioms Kk.IndependentSmall.mass_encodeWeight
#check @Kk.IndependentSmall.supportMask_mem
#print axioms Kk.IndependentSmall.supportMask_mem
#check @Kk.IndependentSmall.supportMask_surj
#print axioms Kk.IndependentSmall.supportMask_surj
#check @Kk.IndependentSmall.encodeWeight_mem
#print axioms Kk.IndependentSmall.encodeWeight_mem
#check @Kk.IndependentSmall.encodeWeight_surj
#print axioms Kk.IndependentSmall.encodeWeight_surj
#check @Kk.IndependentSmall.feasible_encodeWeight_iff
#print axioms Kk.IndependentSmall.feasible_encodeWeight_iff
#check @Kk.IndependentSmall.maxList_le_iff
#print axioms Kk.IndependentSmall.maxList_le_iff
#check @Kk.IndependentSmall.canonicalValue_eq
#print axioms Kk.IndependentSmall.canonicalValue_eq
#check @Kk.IndependentSmall.capacity_map_masks
#print axioms Kk.IndependentSmall.capacity_map_masks
#check @Kk.IndependentSmall.canonical_length
#print axioms Kk.IndependentSmall.canonical_length
#check @Kk.IndependentSmall.readAge_canonical
#print axioms Kk.IndependentSmall.readAge_canonical
#check @Kk.IndependentSmall.readAge_injective_of_length
#print axioms Kk.IndependentSmall.readAge_injective_of_length
#check @Kk.IndependentSmall.encodeAge_length
#print axioms Kk.IndependentSmall.encodeAge_length
#check @Kk.IndependentSmall.readAge_encodeAge
#print axioms Kk.IndependentSmall.readAge_encodeAge
#check @Kk.IndependentSmall.readAge_bounds
#print axioms Kk.IndependentSmall.readAge_bounds
#check @Kk.IndependentSmall.readAge_isAge_iff
#print axioms Kk.IndependentSmall.readAge_isAge_iff
#check @Kk.IndependentSmall.legal_readAge
#print axioms Kk.IndependentSmall.legal_readAge

#check @Kk.IndependentSmall.profileLE_iff_ageLe
#print axioms Kk.IndependentSmall.profileLE_iff_ageLe
#check @Kk.IndependentSmall.profileLT_iff_ageLt
#print axioms Kk.IndependentSmall.profileLT_iff_ageLt
#check @Kk.IndependentSmall.readAge_clipRaw
#print axioms Kk.IndependentSmall.readAge_clipRaw
#check @Kk.IndependentSmall.readAge_clip
#print axioms Kk.IndependentSmall.readAge_clip
#check @Kk.IndependentSmall.mem_clips_iff
#print axioms Kk.IndependentSmall.mem_clips_iff
#check @Kk.IndependentSmall.mem_clips_length
#print axioms Kk.IndependentSmall.mem_clips_length
#check @Kk.IndependentSmall.mem_clips_iff_realClip
#print axioms Kk.IndependentSmall.mem_clips_iff_realClip
#check @Kk.IndependentSmall.mem_covers_iff
#print axioms Kk.IndependentSmall.mem_covers_iff
#check @Kk.IndependentSmall.mem_covers_iff_ageCover
#print axioms Kk.IndependentSmall.mem_covers_iff_ageCover
#check @Kk.IndependentSmall.realCover_exists_table
#print axioms Kk.IndependentSmall.realCover_exists_table
#check @Kk.IndependentSmall.supportMask_singleton
#print axioms Kk.IndependentSmall.supportMask_singleton
#check @Kk.IndependentSmall.supportMask_testBit
#print axioms Kk.IndependentSmall.supportMask_testBit
#check @Kk.IndependentSmall.supportMask_insert_eq
#print axioms Kk.IndependentSmall.supportMask_insert_eq
#check @Kk.IndependentSmall.codeReady_iff_real
#print axioms Kk.IndependentSmall.codeReady_iff_real
#check @Kk.IndependentSmall.deleteMap_eq_succAbove
#print axioms Kk.IndependentSmall.deleteMap_eq_succAbove
#check @Kk.IndependentSmall.supportMask_delete_image
#print axioms Kk.IndependentSmall.supportMask_delete_image
#check @Kk.IndependentSmall.readAge_codeProfile
#print axioms Kk.IndependentSmall.readAge_codeProfile
#check @Kk.IndependentSmall.supportMask_split_image
#print axioms Kk.IndependentSmall.supportMask_split_image
#check @Kk.IndependentSmall.supportMask_positive_singleton_iff
#print axioms Kk.IndependentSmall.supportMask_positive_singleton_iff
#check @Kk.IndependentSmall.readAge_splitProfile
#print axioms Kk.IndependentSmall.readAge_splitProfile

#check @Kk.IndependentSmall.rowCheck_iff
#print axioms Kk.IndependentSmall.rowCheck_iff

#check @Kk.IndependentSmall.statePresent_iff
#print axioms Kk.IndependentSmall.statePresent_iff
#check @Kk.k4_canonical_singleton_cap_two
#print axioms Kk.k4_canonical_singleton_cap_two
#check @Kk.k4_singleton_cap_two_is_age
#print axioms Kk.k4_singleton_cap_two_is_age
#check @Kk.lowerPhysical_private_split_pool
#print axioms Kk.lowerPhysical_private_split_pool
#check @Kk.lowerPhysical_private_split_age
#print axioms Kk.lowerPhysical_private_split_age

#check @Kk.lowerPhysical_compatible_private_daughter
#print axioms Kk.lowerPhysical_compatible_private_daughter
#check @Kk.lowerPhysical_same_child_parent
#print axioms Kk.lowerPhysical_same_child_parent
#check @Kk.lowerPhysical_compatible_front_split
#print axioms Kk.lowerPhysical_compatible_front_split

#check @Kk.lowerPhysical_readAge_map
#print axioms Kk.lowerPhysical_readAge_map
#check @Kk.lowerPhysical_readAge_agree_below
#print axioms Kk.lowerPhysical_readAge_agree_below
#check @Kk.lowerPhysical_readAge_positive_singleton_le_two
#print axioms Kk.lowerPhysical_readAge_positive_singleton_le_two
#check @Kk.lowerPhysical_supportImage_section
#print axioms Kk.lowerPhysical_supportImage_section
#check @Kk.lowerPhysical_supportImage_avoids
#print axioms Kk.lowerPhysical_supportImage_avoids
#check @Kk.lowerPhysical_target_front_split_intervals
#print axioms Kk.lowerPhysical_target_front_split_intervals

#check @Kk.lowerPhysical_parent_swap
#print axioms Kk.lowerPhysical_parent_swap
#check @Kk.lowerPhysical_supportImage_parent_swap
#print axioms Kk.lowerPhysical_supportImage_parent_swap
#check @Kk.lowerPhysical_split_age_swap
#print axioms Kk.lowerPhysical_split_age_swap
#check @Kk.lowerPhysical_target_sorted_after_split
#print axioms Kk.lowerPhysical_target_sorted_after_split
#check @Kk.lowerPhysical_compatible_ordered_front_split
#print axioms Kk.lowerPhysical_compatible_ordered_front_split
#check @Kk.lowerPhysical_compatible_chronological_front_split
#print axioms Kk.lowerPhysical_compatible_chronological_front_split

#check @Kk.independentPastZeros_refine
#print axioms Kk.independentPastZeros_refine
#check @Kk.independentPast_insert
#print axioms Kk.independentPast_insert
#check @Kk.independentSmall_codeReady_erasure
#print axioms Kk.independentSmall_codeReady_erasure
#check @Kk.lowerPhysical_readAge_zero_cut
#print axioms Kk.lowerPhysical_readAge_zero_cut
#check @Kk.independentCheckpoint_code
#print axioms Kk.independentCheckpoint_code

#check @Kk.independentCheckpoint_root
#print axioms Kk.independentCheckpoint_root
#check @Kk.independentCheckpoint_cover
#print axioms Kk.independentCheckpoint_cover
#check @Kk.IndependentSmall.orderedSplit_label_data
#print axioms Kk.IndependentSmall.orderedSplit_label_data
#check @Kk.IndependentSmall.readAge_splitProfile_clipped
#print axioms Kk.IndependentSmall.readAge_splitProfile_clipped
#check @Kk.independentCheckpoint_split
#print axioms Kk.independentCheckpoint_split

#check @Kk.terminalDescends_map
#print axioms Kk.terminalDescends_map
#check @Kk.terminalDescends_empty
#print axioms Kk.terminalDescends_empty
#check @Kk.terminalDescends_level
#print axioms Kk.terminalDescends_level
#check @Kk.lowerPhysical_same_level_common_extension
#print axioms Kk.lowerPhysical_same_level_common_extension
#check @Kk.lowerPhysical_lex_asymm
#print axioms Kk.lowerPhysical_lex_asymm
#check @Kk.lowerPhysical_fin_bijection_labels
#print axioms Kk.lowerPhysical_fin_bijection_labels
#check @Kk.terminalDescends_unique_labels
#print axioms Kk.terminalDescends_unique_labels
#check @Kk.terminalFrontAt_unique
#print axioms Kk.terminalFrontAt_unique
#check @Kk.terminalFrontReader_eq
#print axioms Kk.terminalFrontReader_eq
#check @Kk.terminalFrontProfile_eq
#print axioms Kk.terminalFrontProfile_eq
#check @Kk.terminalFrontAt_interval
#print axioms Kk.terminalFrontAt_interval
#check @Kk.terminalDescends_insert_code
#print axioms Kk.terminalDescends_insert_code

#check @Kk.IndependentSmall.outgoing_cases
#print axioms Kk.IndependentSmall.outgoing_cases
#check @Kk.IndependentSmall.certificate_successor_present
#print axioms Kk.IndependentSmall.certificate_successor_present
#check @Kk.IndependentSmall.encodeAge_readAge
#print axioms Kk.IndependentSmall.encodeAge_readAge
#check @Kk.IndependentSmall.readAge_codeProfile_image
#print axioms Kk.IndependentSmall.readAge_codeProfile_image
#check @Kk.TerminalCompletion.frontAt
#print axioms Kk.TerminalCompletion.frontAt
#check @Kk.independentCheckpoint_terminal_completion
#print axioms Kk.independentCheckpoint_terminal_completion
