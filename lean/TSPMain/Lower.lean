/-
Copyright (c) 2026 Özgün Barış Kır and Bora Çetin. All rights reserved.
Released under the MIT license as described in the file LICENSE.
-/
import TSPConstant.Cert.Lower
-- BEGIN gen_shards m0652 imports
import TSPShards.Lower.J3072.S0
import TSPShards.Lower.J3072.S1
import TSPShards.Lower.J3072.S2
import TSPShards.Lower.J3072.S3
import TSPShards.Lower.Tb.S00
import TSPShards.Lower.Tb.S01
import TSPShards.Lower.Tb.S02
import TSPShards.Lower.Tb.S03
import TSPShards.Lower.Tb.S04
import TSPShards.Lower.Tb.S05
import TSPShards.Lower.Tb.S06
import TSPShards.Lower.Tb.S07
import TSPShards.Lower.Tb.S08
import TSPShards.Lower.Tb.S09
import TSPShards.Lower.Tb.S10
import TSPShards.Lower.Tb.S11
import TSPShards.Lower.Tb.S12
import TSPShards.Lower.Tb.S13
import TSPShards.Lower.Tb.S14
import TSPShards.Lower.Tb.S15
import TSPShards.Lower.Tb.S16
import TSPShards.Lower.Tb.S17
import TSPShards.Lower.Tb.S18
import TSPShards.Lower.Tb.S19
import TSPShards.Lower.Tb.S20
import TSPShards.Lower.Tb.S21
import TSPShards.Lower.Tb.S22
import TSPShards.Lower.Tb.S23
import TSPShards.Lower.Tb.S24
import TSPShards.Lower.Tb.S25
import TSPShards.Lower.Tb.S26
import TSPShards.Lower.Tb.S27
import TSPShards.Lower.Tb.S28
import TSPShards.Lower.Tb.S29
import TSPShards.Lower.Tb.S30
import TSPShards.Lower.Tb.S31
import TSPShards.Lower.Tb.S32
import TSPShards.Lower.Tb.S33
import TSPShards.Lower.Tb.S34
import TSPShards.Lower.Tb.S35
import TSPShards.Lower.Tb.S36
import TSPShards.Lower.Tb.S37
-- END gen_shards m0652 imports
-- BEGIN gen_shards m0663 imports
import TSPShards.Lower.JF49152.S00
import TSPShards.Lower.JF49152.S01
import TSPShards.Lower.JF49152.S02
import TSPShards.Lower.JF49152.S03
import TSPShards.Lower.JF49152.S04
import TSPShards.Lower.JF49152.S05
import TSPShards.Lower.JF49152.S06
import TSPShards.Lower.JF49152.S07
import TSPShards.Lower.JF49152.S08
import TSPShards.Lower.JF49152.S09
import TSPShards.Lower.JF49152.S10
import TSPShards.Lower.JF49152.S11
import TSPShards.Lower.JF49152.S12
import TSPShards.Lower.JF49152.S13
import TSPShards.Lower.JF49152.S14
import TSPShards.Lower.JF49152.S15
import TSPShards.Lower.JF49152.S16
import TSPShards.Lower.JF49152.S17
import TSPShards.Lower.JF49152.S18
import TSPShards.Lower.JF49152.S19
import TSPShards.Lower.JF49152.S20
import TSPShards.Lower.JF49152.S21
import TSPShards.Lower.JF49152.S22
import TSPShards.Lower.JF49152.S23
import TSPShards.Lower.JF49152.S24
import TSPShards.Lower.JF49152.S25
import TSPShards.Lower.JF49152.S26
import TSPShards.Lower.JF49152.S27
import TSPShards.Lower.JF49152.S28
import TSPShards.Lower.JF49152.S29
import TSPShards.Lower.JF49152.S30
import TSPShards.Lower.JF49152.S31
import TSPShards.Lower.JF49152.S32
import TSPShards.Lower.JF49152.S33
import TSPShards.Lower.JF49152.S34
import TSPShards.Lower.JF49152.S35
import TSPShards.Lower.JF49152.S36
import TSPShards.Lower.JF49152.S37
import TSPShards.Lower.JF49152.S38
import TSPShards.Lower.JF49152.S39
import TSPShards.Lower.JF49152.S40
import TSPShards.Lower.JF49152.S41
import TSPShards.Lower.JF49152.S42
import TSPShards.Lower.JF49152.S43
import TSPShards.Lower.JF49152.S44
import TSPShards.Lower.JF49152.S45
import TSPShards.Lower.JF49152.S46
import TSPShards.Lower.JF49152.S47
import TSPShards.Lower.JF49152.S48
import TSPShards.Lower.JF49152.S49
import TSPShards.Lower.JF49152.S50
import TSPShards.Lower.JF49152.S51
import TSPShards.Lower.JF49152.S52
import TSPShards.Lower.JF49152.S53
import TSPShards.Lower.JF49152.S54
import TSPShards.Lower.JF49152.S55
import TSPShards.Lower.JF49152.S56
import TSPShards.Lower.JF49152.S57
import TSPShards.Lower.JF49152.S58
import TSPShards.Lower.JF49152.S59
import TSPShards.Lower.JF49152.S60
import TSPShards.Lower.JF49152.S61
import TSPShards.Lower.JF49152.S62
import TSPShards.Lower.JF49152.S63
import TSPShards.Lower.JF49152.S64
import TSPShards.Lower.JF49152.S65
import TSPShards.Lower.JF49152.S66
import TSPShards.Lower.JF49152.S67
import TSPShards.Lower.JF49152.S68
import TSPShards.Lower.JF49152.S69
import TSPShards.Lower.JF49152.S70
import TSPShards.Lower.JF49152.S71
import TSPShards.Lower.JF49152.S72
import TSPShards.Lower.JF49152.S73
import TSPShards.Lower.JF49152.S74
import TSPShards.Lower.JF49152.S75
import TSPShards.Lower.JF49152.S76
import TSPShards.Lower.JF49152.S77
import TSPShards.Lower.JF49152.S78
import TSPShards.Lower.JF49152.S79
import TSPShards.Lower.JF49152.S80
import TSPShards.Lower.JF49152.S81
import TSPShards.Lower.JF49152.S82
import TSPShards.Lower.JF49152.S83
import TSPShards.Lower.JF49152.S84
import TSPShards.Lower.JF49152.S85
import TSPShards.Lower.JF49152.S86
import TSPShards.Lower.JF49152.S87
import TSPShards.Lower.JF49152.S88
import TSPShards.Lower.JF49152.S89
import TSPShards.Lower.JF49152.S90
import TSPShards.Lower.JF49152.S91
import TSPShards.Lower.JF49152.S92
import TSPShards.Lower.JF49152.S93
import TSPShards.Lower.TFc.S00
import TSPShards.Lower.TFc.S01
import TSPShards.Lower.TFc.S02
import TSPShards.Lower.TFc.S03
import TSPShards.Lower.TFc.S04
import TSPShards.Lower.TFc.S05
import TSPShards.Lower.TFc.S06
import TSPShards.Lower.TFc.S07
import TSPShards.Lower.TFc.S08
import TSPShards.Lower.TFc.S09
import TSPShards.Lower.TFc.S10
import TSPShards.Lower.TFc.S11
import TSPShards.Lower.TFc.S12
import TSPShards.Lower.TFc.S13
import TSPShards.Lower.TFc.S14
import TSPShards.Lower.TFc.S15
import TSPShards.Lower.TFc.S16
import TSPShards.Lower.TFc.S17
import TSPShards.Lower.TFc.S18
import TSPShards.Lower.TFc.S19
import TSPShards.Lower.TFc.S20
import TSPShards.Lower.T2h7.S00
import TSPShards.Lower.T2h7.S01
import TSPShards.Lower.T2h7.S02
import TSPShards.Lower.T2h7.S03
import TSPShards.Lower.T2h7.S04
import TSPShards.Lower.T2h7.S05
import TSPShards.Lower.T2h7.S06
import TSPShards.Lower.T2h7.S07
import TSPShards.Lower.T2h7.S08
import TSPShards.Lower.T2h7.S09
import TSPShards.Lower.T2h7.S10
import TSPShards.Lower.T2h7.S11
import TSPShards.Lower.T2h7.S12
import TSPShards.Lower.T2h7.S13
import TSPShards.Lower.T2h7.S14
import TSPShards.Lower.T2h7.S15
import TSPShards.Lower.T2h7.S16
import TSPShards.Lower.T2h7.S17
import TSPShards.Lower.T2h7.S18
import TSPShards.Lower.T2h7.S19
import TSPShards.Lower.T2h7.S20
import TSPShards.Lower.T2h7.S21
import TSPShards.Lower.T2h7.S22
import TSPShards.Lower.T2h7.S23
import TSPShards.Lower.T2h7.S24
import TSPShards.Lower.T2h7.S25
import TSPShards.Lower.T2h7.S26
import TSPShards.Lower.T2h7.S27
import TSPShards.Lower.T2h7.S28
import TSPShards.Lower.T2h7.S29
import TSPShards.Lower.T2h7.S30
import TSPShards.Lower.T2h7.S31
import TSPShards.Lower.T2h7.S32
import TSPShards.Lower.T2h7.S33
import TSPShards.Lower.T2h7.S34
import TSPShards.Lower.T2h7.S35
import TSPShards.Lower.T2h7.S36
import TSPShards.Lower.T2h7.S37
import TSPShards.Lower.T2h7.S38
import TSPShards.Lower.T2h7.S39
import TSPShards.Lower.T2h7.S40
import TSPShards.Lower.T2h7.S41
import TSPShards.Lower.T2h7.S42
import TSPShards.Lower.T2h7.S43
import TSPShards.Lower.T2h7.S44
import TSPShards.Lower.T2h7.S45
import TSPShards.Lower.T2h7.S46
import TSPShards.Lower.T2h7.S47
import TSPShards.Lower.T2h7.S48
import TSPShards.Lower.T2h7.S49
import TSPShards.Lower.T2h7.S50
import TSPShards.Lower.T2h7.S51
import TSPShards.Lower.T2h7.S52
import TSPShards.Lower.T2h7.S53
import TSPShards.Lower.T2h7.S54
import TSPShards.Lower.T2h7.S55
import TSPShards.Lower.T2h7.S56
import TSPShards.Lower.T2h7.S57
import TSPShards.Lower.T2h7.S58
import TSPShards.Lower.T2h7.S59
import TSPShards.Lower.T2h7.S60
import TSPShards.Lower.T2h7.S61
import TSPShards.Lower.T2h7.S62
import TSPShards.Lower.T2h7.S63
import TSPShards.Lower.T2h7.S64
import TSPShards.Lower.T2h7.S65
import TSPShards.Lower.T2h7.S66
import TSPShards.Lower.T2h7.S67
import TSPShards.Lower.T2h7.S68
import TSPShards.Lower.T2h7.S69
import TSPShards.Lower.T2h7.S70
import TSPShards.Lower.T2h7.S71
import TSPShards.Lower.T2h7.S72
import TSPShards.Lower.T2h7.S73
import TSPShards.Lower.T2h7.S74
import TSPShards.Lower.T2h7.S75
import TSPShards.Lower.T2h7.S76
import TSPShards.Lower.T2h7.S77
import TSPShards.Lower.T2h7.S78
import TSPShards.Lower.T2h7.S79
import TSPShards.Lower.T2h7.S80
import TSPShards.Lower.T2h7.S81
import TSPShards.Lower.T2h7.S82
import TSPShards.Lower.T2h7.S83
import TSPShards.Lower.T2h7.S84
import TSPShards.Lower.T2h7.S85
import TSPShards.Lower.T2h7.S86
import TSPShards.Lower.T2h7.S87
import TSPShards.Lower.T2h7.S88
import TSPShards.Lower.T2h7.S89
import TSPShards.Lower.T2h7.S90
import TSPShards.Lower.T3h5.S00
import TSPShards.Lower.T3h5.S01
import TSPShards.Lower.T3h5.S02
import TSPShards.Lower.T3h5.S03
import TSPShards.Lower.T3h5.S04
import TSPShards.Lower.T3h5.S05
import TSPShards.Lower.T3h5.S06
import TSPShards.Lower.T3h5.S07
import TSPShards.Lower.T3h5.S08
import TSPShards.Lower.T3h5.S09
import TSPShards.Lower.T3h5.S10
import TSPShards.Lower.T3h5.S11
import TSPShards.Lower.T3h5.S12
import TSPShards.Lower.T3h5.S13
import TSPShards.Lower.T3h5.S14
import TSPShards.Lower.T3h5.S15
import TSPShards.Lower.T3h5.S16
import TSPShards.Lower.T3h5.S17
import TSPShards.Lower.T3h5.S18
import TSPShards.Lower.T3h5.S19
import TSPShards.Lower.T3h5.S20
import TSPShards.Lower.T3h5.S21
import TSPShards.Lower.T3h5.S22
import TSPShards.Lower.T3h5.S23
import TSPShards.Lower.T3h5.S24
import TSPShards.Lower.T3h5.S25
import TSPShards.Lower.T3h5.S26
import TSPShards.Lower.T3h5.S27
import TSPShards.Lower.T3h5.S28
import TSPShards.Lower.T3h5.S29
import TSPShards.Lower.T3h5.S30
import TSPShards.Lower.T3h5.S31
import TSPShards.Lower.T3h5.S32
import TSPShards.Lower.T3h5.S33
import TSPShards.Lower.T3h5.S34
import TSPShards.Lower.T3h5.S35
import TSPShards.Lower.T3h5.S36
import TSPShards.Lower.T3h5.S37
import TSPShards.Lower.T3h5.S38
import TSPShards.Lower.T3h5.S39
import TSPShards.Lower.T3h5.S40
import TSPShards.Lower.T3h5.S41
import TSPShards.Lower.T3h5.S42
import TSPShards.Lower.T3h5.S43
import TSPShards.Lower.T3h5.S44
import TSPShards.Lower.T3h5.S45
import TSPShards.Lower.T3h5.S46
import TSPShards.Lower.T3h5.S47
import TSPShards.Lower.T3h5.S48
import TSPShards.Lower.T3h5.S49
import TSPShards.Lower.T3h5.S50
import TSPShards.Lower.T3h5.S51
import TSPShards.Lower.T3h5.S52
import TSPShards.Lower.T3h5.S53
import TSPShards.Lower.T3h5.S54
import TSPShards.Lower.T3h5.S55
import TSPShards.Lower.T3h5.S56
import TSPShards.Lower.Ah7.S0
import TSPShards.Lower.Ah7.S1
import TSPShards.Lower.Ah7.S2
import TSPShards.Lower.Ah7.S3
import TSPShards.Lower.Ah7.S4
import TSPShards.Lower.Ah7.S5
import TSPShards.Lower.Ah7.S6
import TSPShards.Lower.Ah7.S7
import TSPShards.Lower.Mh3t.S0
import TSPShards.Lower.Wn40.S0
import TSPShards.Lower.Wn40.S1
import TSPShards.Lower.Wn40.S2
-- END gen_shards m0663 imports
-- BEGIN gen_shards m06656 imports
import TSPConstant.Cert.T2RingSound
import TSPConstant.Cert.T3BSound
import TSPConstant.Cert.MbarQuickSound
import TSPShards.Lower.JF393216.S000
import TSPShards.Lower.JF393216.S001
import TSPShards.Lower.JF393216.S002
import TSPShards.Lower.JF393216.S003
import TSPShards.Lower.JF393216.S004
import TSPShards.Lower.JF393216.S005
import TSPShards.Lower.JF393216.S006
import TSPShards.Lower.JF393216.S007
import TSPShards.Lower.JF393216.S008
import TSPShards.Lower.JF393216.S009
import TSPShards.Lower.JF393216.S010
import TSPShards.Lower.JF393216.S011
import TSPShards.Lower.JF393216.S012
import TSPShards.Lower.JF393216.S013
import TSPShards.Lower.JF393216.S014
import TSPShards.Lower.JF393216.S015
import TSPShards.Lower.JF393216.S016
import TSPShards.Lower.JF393216.S017
import TSPShards.Lower.JF393216.S018
import TSPShards.Lower.JF393216.S019
import TSPShards.Lower.JF393216.S020
import TSPShards.Lower.JF393216.S021
import TSPShards.Lower.JF393216.S022
import TSPShards.Lower.JF393216.S023
import TSPShards.Lower.JF393216.S024
import TSPShards.Lower.JF393216.S025
import TSPShards.Lower.JF393216.S026
import TSPShards.Lower.JF393216.S027
import TSPShards.Lower.JF393216.S028
import TSPShards.Lower.JF393216.S029
import TSPShards.Lower.JF393216.S030
import TSPShards.Lower.JF393216.S031
import TSPShards.Lower.JF393216.S032
import TSPShards.Lower.JF393216.S033
import TSPShards.Lower.JF393216.S034
import TSPShards.Lower.JF393216.S035
import TSPShards.Lower.JF393216.S036
import TSPShards.Lower.JF393216.S037
import TSPShards.Lower.JF393216.S038
import TSPShards.Lower.JF393216.S039
import TSPShards.Lower.JF393216.S040
import TSPShards.Lower.JF393216.S041
import TSPShards.Lower.JF393216.S042
import TSPShards.Lower.JF393216.S043
import TSPShards.Lower.JF393216.S044
import TSPShards.Lower.JF393216.S045
import TSPShards.Lower.JF393216.S046
import TSPShards.Lower.JF393216.S047
import TSPShards.Lower.JF393216.S048
import TSPShards.Lower.JF393216.S049
import TSPShards.Lower.JF393216.S050
import TSPShards.Lower.JF393216.S051
import TSPShards.Lower.JF393216.S052
import TSPShards.Lower.JF393216.S053
import TSPShards.Lower.JF393216.S054
import TSPShards.Lower.JF393216.S055
import TSPShards.Lower.JF393216.S056
import TSPShards.Lower.JF393216.S057
import TSPShards.Lower.JF393216.S058
import TSPShards.Lower.JF393216.S059
import TSPShards.Lower.JF393216.S060
import TSPShards.Lower.JF393216.S061
import TSPShards.Lower.JF393216.S062
import TSPShards.Lower.JF393216.S063
import TSPShards.Lower.JF393216.S064
import TSPShards.Lower.JF393216.S065
import TSPShards.Lower.JF393216.S066
import TSPShards.Lower.JF393216.S067
import TSPShards.Lower.JF393216.S068
import TSPShards.Lower.JF393216.S069
import TSPShards.Lower.JF393216.S070
import TSPShards.Lower.JF393216.S071
import TSPShards.Lower.JF393216.S072
import TSPShards.Lower.JF393216.S073
import TSPShards.Lower.JF393216.S074
import TSPShards.Lower.JF393216.S075
import TSPShards.Lower.JF393216.S076
import TSPShards.Lower.JF393216.S077
import TSPShards.Lower.JF393216.S078
import TSPShards.Lower.JF393216.S079
import TSPShards.Lower.JF393216.S080
import TSPShards.Lower.JF393216.S081
import TSPShards.Lower.JF393216.S082
import TSPShards.Lower.JF393216.S083
import TSPShards.Lower.JF393216.S084
import TSPShards.Lower.JF393216.S085
import TSPShards.Lower.JF393216.S086
import TSPShards.Lower.JF393216.S087
import TSPShards.Lower.JF393216.S088
import TSPShards.Lower.JF393216.S089
import TSPShards.Lower.JF393216.S090
import TSPShards.Lower.JF393216.S091
import TSPShards.Lower.JF393216.S092
import TSPShards.Lower.JF393216.S093
import TSPShards.Lower.JF393216.S094
import TSPShards.Lower.JF393216.S095
import TSPShards.Lower.JF393216.S096
import TSPShards.Lower.JF393216.S097
import TSPShards.Lower.JF393216.S098
import TSPShards.Lower.JF393216.S099
import TSPShards.Lower.JF393216.S100
import TSPShards.Lower.JF393216.S101
import TSPShards.Lower.JF393216.S102
import TSPShards.Lower.JF393216.S103
import TSPShards.Lower.JF393216.S104
import TSPShards.Lower.JF393216.S105
import TSPShards.Lower.JF393216.S106
import TSPShards.Lower.JF393216.S107
import TSPShards.Lower.JF393216.S108
import TSPShards.Lower.JF393216.S109
import TSPShards.Lower.JF393216.S110
import TSPShards.Lower.JF393216.S111
import TSPShards.Lower.JF393216.S112
import TSPShards.Lower.JF393216.S113
import TSPShards.Lower.JF393216.S114
import TSPShards.Lower.JF393216.S115
import TSPShards.Lower.JF393216.S116
import TSPShards.Lower.JF393216.S117
import TSPShards.Lower.JF393216.S118
import TSPShards.Lower.JF393216.S119
import TSPShards.Lower.JF393216.S120
import TSPShards.Lower.JF393216.S121
import TSPShards.Lower.JF393216.S122
import TSPShards.Lower.JF393216.S123
import TSPShards.Lower.JF393216.S124
import TSPShards.Lower.JF393216.S125
import TSPShards.Lower.JF393216.S126
import TSPShards.Lower.JF393216.S127
import TSPShards.Lower.JF393216.S128
import TSPShards.Lower.JF393216.S129
import TSPShards.Lower.JF393216.S130
import TSPShards.Lower.JF393216.S131
import TSPShards.Lower.JF393216.S132
import TSPShards.Lower.JF393216.S133
import TSPShards.Lower.JF393216.S134
import TSPShards.Lower.JF393216.S135
import TSPShards.Lower.JF393216.S136
import TSPShards.Lower.JF393216.S137
import TSPShards.Lower.JF393216.S138
import TSPShards.Lower.JF393216.S139
import TSPShards.Lower.JF393216.S140
import TSPShards.Lower.JF393216.S141
import TSPShards.Lower.JF393216.S142
import TSPShards.Lower.JF393216.S143
import TSPShards.Lower.JF393216.S144
import TSPShards.Lower.JF393216.S145
import TSPShards.Lower.JF393216.S146
import TSPShards.Lower.JF393216.S147
import TSPShards.Lower.JF393216.S148
import TSPShards.Lower.JF393216.S149
import TSPShards.Lower.JF393216.S150
import TSPShards.Lower.JF393216.S151
import TSPShards.Lower.JF393216.S152
import TSPShards.Lower.JF393216.S153
import TSPShards.Lower.JF393216.S154
import TSPShards.Lower.JF393216.S155
import TSPShards.Lower.JF393216.S156
import TSPShards.Lower.JF393216.S157
import TSPShards.Lower.JF393216.S158
import TSPShards.Lower.JF393216.S159
import TSPShards.Lower.JF393216.S160
import TSPShards.Lower.JF393216.S161
import TSPShards.Lower.JF393216.S162
import TSPShards.Lower.JF393216.S163
import TSPShards.Lower.JF393216.S164
import TSPShards.Lower.JF393216.S165
import TSPShards.Lower.JF393216.S166
import TSPShards.Lower.JF393216.S167
import TSPShards.Lower.JF393216.S168
import TSPShards.Lower.JF393216.S169
import TSPShards.Lower.JF393216.S170
import TSPShards.Lower.JF393216.S171
import TSPShards.Lower.JF393216.S172
import TSPShards.Lower.JF393216.S173
import TSPShards.Lower.JF393216.S174
import TSPShards.Lower.JF393216.S175
import TSPShards.Lower.JF393216.S176
import TSPShards.Lower.JF393216.S177
import TSPShards.Lower.JF393216.S178
import TSPShards.Lower.JF393216.S179
import TSPShards.Lower.TFf.S0000
import TSPShards.Lower.TFf.S0001
import TSPShards.Lower.TFf.S0002
import TSPShards.Lower.TFf.S0003
import TSPShards.Lower.TFf.S0004
import TSPShards.Lower.TFf.S0005
import TSPShards.Lower.TFf.S0006
import TSPShards.Lower.TFf.S0007
import TSPShards.Lower.TFf.S0008
import TSPShards.Lower.TFf.S0009
import TSPShards.Lower.TFf.S0010
import TSPShards.Lower.TFf.S0011
import TSPShards.Lower.TFf.S0012
import TSPShards.Lower.TFf.S0013
import TSPShards.Lower.TFf.S0014
import TSPShards.Lower.TFf.S0015
import TSPShards.Lower.TFf.S0016
import TSPShards.Lower.TFf.S0017
import TSPShards.Lower.TFf.S0018
import TSPShards.Lower.TFf.S0019
import TSPShards.Lower.TFf.S0020
import TSPShards.Lower.TFf.S0021
import TSPShards.Lower.TFf.S0022
import TSPShards.Lower.TFf.S0023
import TSPShards.Lower.TFf.S0024
import TSPShards.Lower.TFf.S0025
import TSPShards.Lower.TFf.S0026
import TSPShards.Lower.TFf.S0027
import TSPShards.Lower.TFf.S0028
import TSPShards.Lower.TFf.S0029
import TSPShards.Lower.TFf.S0030
import TSPShards.Lower.TFf.S0031
import TSPShards.Lower.TFf.S0032
import TSPShards.Lower.TFf.S0033
import TSPShards.Lower.TFf.S0034
import TSPShards.Lower.TFf.S0035
import TSPShards.Lower.TFf.S0036
import TSPShards.Lower.TFf.S0037
import TSPShards.Lower.TFf.S0038
import TSPShards.Lower.TFf.S0039
import TSPShards.Lower.TFf.S0040
import TSPShards.Lower.TFf.S0041
import TSPShards.Lower.TFf.S0042
import TSPShards.Lower.TFf.S0043
import TSPShards.Lower.TFf.S0044
import TSPShards.Lower.TFf.S0045
import TSPShards.Lower.TFf.S0046
import TSPShards.Lower.TFf.S0047
import TSPShards.Lower.TFf.S0048
import TSPShards.Lower.TFf.S0049
import TSPShards.Lower.TFf.S0050
import TSPShards.Lower.TFf.S0051
import TSPShards.Lower.TFf.S0052
import TSPShards.Lower.TFf.S0053
import TSPShards.Lower.TFf.S0054
import TSPShards.Lower.TFf.S0055
import TSPShards.Lower.TFf.S0056
import TSPShards.Lower.TFf.S0057
import TSPShards.Lower.TFf.S0058
import TSPShards.Lower.TFf.S0059
import TSPShards.Lower.TFf.S0060
import TSPShards.Lower.TFf.S0061
import TSPShards.Lower.TFf.S0062
import TSPShards.Lower.TFf.S0063
import TSPShards.Lower.TFf.S0064
import TSPShards.Lower.TFf.S0065
import TSPShards.Lower.TFf.S0066
import TSPShards.Lower.TFf.S0067
import TSPShards.Lower.TFf.S0068
import TSPShards.Lower.TFf.S0069
import TSPShards.Lower.TFf.S0070
import TSPShards.Lower.TFf.S0071
import TSPShards.Lower.TFf.S0072
import TSPShards.Lower.TFf.S0073
import TSPShards.Lower.TFf.S0074
import TSPShards.Lower.TFf.S0075
import TSPShards.Lower.TFf.S0076
import TSPShards.Lower.TFf.S0077
import TSPShards.Lower.TFf.S0078
import TSPShards.Lower.TFf.S0079
import TSPShards.Lower.TFf.S0080
import TSPShards.Lower.TFf.S0081
import TSPShards.Lower.TFf.S0082
import TSPShards.Lower.TFf.S0083
import TSPShards.Lower.TFf.S0084
import TSPShards.Lower.TFf.S0085
import TSPShards.Lower.TFf.S0086
import TSPShards.Lower.TFf.S0087
import TSPShards.Lower.TFf.S0088
import TSPShards.Lower.TFf.S0089
import TSPShards.Lower.TFf.S0090
import TSPShards.Lower.TFf.S0091
import TSPShards.Lower.TFf.S0092
import TSPShards.Lower.TFf.S0093
import TSPShards.Lower.TFf.S0094
import TSPShards.Lower.TFf.S0095
import TSPShards.Lower.TFf.S0096
import TSPShards.Lower.TFf.S0097
import TSPShards.Lower.TFf.S0098
import TSPShards.Lower.TFf.S0099
import TSPShards.Lower.TFf.S0100
import TSPShards.Lower.TFf.S0101
import TSPShards.Lower.TFf.S0102
import TSPShards.Lower.TFf.S0103
import TSPShards.Lower.TFf.S0104
import TSPShards.Lower.TFf.S0105
import TSPShards.Lower.TFf.S0106
import TSPShards.Lower.TFf.S0107
import TSPShards.Lower.TFf.S0108
import TSPShards.Lower.TFf.S0109
import TSPShards.Lower.TFf.S0110
import TSPShards.Lower.TFf.S0111
import TSPShards.Lower.TFf.S0112
import TSPShards.Lower.TFf.S0113
import TSPShards.Lower.TFf.S0114
import TSPShards.Lower.TFf.S0115
import TSPShards.Lower.TFf.S0116
import TSPShards.Lower.TFf.S0117
import TSPShards.Lower.TFf.S0118
import TSPShards.Lower.TFf.S0119
import TSPShards.Lower.TFf.S0120
import TSPShards.Lower.TFf.S0121
import TSPShards.Lower.TFf.S0122
import TSPShards.Lower.TFf.S0123
import TSPShards.Lower.TFf.S0124
import TSPShards.Lower.TFf.S0125
import TSPShards.Lower.TFf.S0126
import TSPShards.Lower.TFf.S0127
import TSPShards.Lower.TFf.S0128
import TSPShards.Lower.TFf.S0129
import TSPShards.Lower.TFf.S0130
import TSPShards.Lower.TFf.S0131
import TSPShards.Lower.TFf.S0132
import TSPShards.Lower.TFf.S0133
import TSPShards.Lower.TFf.S0134
import TSPShards.Lower.TFf.S0135
import TSPShards.Lower.TFf.S0136
import TSPShards.Lower.TFf.S0137
import TSPShards.Lower.TFf.S0138
import TSPShards.Lower.TFf.S0139
import TSPShards.Lower.TFf.S0140
import TSPShards.Lower.TFf.S0141
import TSPShards.Lower.TFf.S0142
import TSPShards.Lower.TFf.S0143
import TSPShards.Lower.TFf.S0144
import TSPShards.Lower.TFf.S0145
import TSPShards.Lower.TFf.S0146
import TSPShards.Lower.TFf.S0147
import TSPShards.Lower.TFf.S0148
import TSPShards.Lower.TFf.S0149
import TSPShards.Lower.TFf.S0150
import TSPShards.Lower.TFf.S0151
import TSPShards.Lower.TFf.S0152
import TSPShards.Lower.TFf.S0153
import TSPShards.Lower.TFf.S0154
import TSPShards.Lower.TFf.S0155
import TSPShards.Lower.TFf.S0156
import TSPShards.Lower.TFf.S0157
import TSPShards.Lower.TFf.S0158
import TSPShards.Lower.TFf.S0159
import TSPShards.Lower.TFf.S0160
import TSPShards.Lower.TFf.S0161
import TSPShards.Lower.TFf.S0162
import TSPShards.Lower.TFf.S0163
import TSPShards.Lower.TFf.S0164
import TSPShards.Lower.TFf.S0165
import TSPShards.Lower.TFf.S0166
import TSPShards.Lower.TFf.S0167
import TSPShards.Lower.TFf.S0168
import TSPShards.Lower.TFf.S0169
import TSPShards.Lower.TFf.S0170
import TSPShards.Lower.TFf.S0171
import TSPShards.Lower.TFf.S0172
import TSPShards.Lower.TFf.S0173
import TSPShards.Lower.TFf.S0174
import TSPShards.Lower.TFf.S0175
import TSPShards.Lower.TFf.S0176
import TSPShards.Lower.TFf.S0177
import TSPShards.Lower.TFf.S0178
import TSPShards.Lower.TFf.S0179
import TSPShards.Lower.TFf.S0180
import TSPShards.Lower.TFf.S0181
import TSPShards.Lower.TFf.S0182
import TSPShards.Lower.TFf.S0183
import TSPShards.Lower.TFf.S0184
import TSPShards.Lower.TFf.S0185
import TSPShards.Lower.TFf.S0186
import TSPShards.Lower.TFf.S0187
import TSPShards.Lower.TFf.S0188
import TSPShards.Lower.TFf.S0189
import TSPShards.Lower.TFf.S0190
import TSPShards.Lower.TFf.S0191
import TSPShards.Lower.TFf.S0192
import TSPShards.Lower.TFf.S0193
import TSPShards.Lower.TFf.S0194
import TSPShards.Lower.TFf.S0195
import TSPShards.Lower.TFf.S0196
import TSPShards.Lower.TFf.S0197
import TSPShards.Lower.TFf.S0198
import TSPShards.Lower.TFf.S0199
import TSPShards.Lower.TFf.S0200
import TSPShards.Lower.TFf.S0201
import TSPShards.Lower.TFf.S0202
import TSPShards.Lower.TFf.S0203
import TSPShards.Lower.TFf.S0204
import TSPShards.Lower.TFf.S0205
import TSPShards.Lower.TFf.S0206
import TSPShards.Lower.TFf.S0207
import TSPShards.Lower.TFf.S0208
import TSPShards.Lower.TFf.S0209
import TSPShards.Lower.TFf.S0210
import TSPShards.Lower.TFf.S0211
import TSPShards.Lower.TFf.S0212
import TSPShards.Lower.TFf.S0213
import TSPShards.Lower.TFf.S0214
import TSPShards.Lower.TFf.S0215
import TSPShards.Lower.TFf.S0216
import TSPShards.Lower.TFf.S0217
import TSPShards.Lower.TFf.S0218
import TSPShards.Lower.TFf.S0219
import TSPShards.Lower.TFf.S0220
import TSPShards.Lower.TFf.S0221
import TSPShards.Lower.TFf.S0222
import TSPShards.Lower.TFf.S0223
import TSPShards.Lower.TFf.S0224
import TSPShards.Lower.TFf.S0225
import TSPShards.Lower.TFf.S0226
import TSPShards.Lower.TFf.S0227
import TSPShards.Lower.TFf.S0228
import TSPShards.Lower.TFf.S0229
import TSPShards.Lower.TFf.S0230
import TSPShards.Lower.TFf.S0231
import TSPShards.Lower.TFf.S0232
import TSPShards.Lower.TFf.S0233
import TSPShards.Lower.TFf.S0234
import TSPShards.Lower.TFf.S0235
import TSPShards.Lower.TFf.S0236
import TSPShards.Lower.TFf.S0237
import TSPShards.Lower.TFf.S0238
import TSPShards.Lower.TFf.S0239
import TSPShards.Lower.TFf.S0240
import TSPShards.Lower.TFf.S0241
import TSPShards.Lower.TFf.S0242
import TSPShards.Lower.TFf.S0243
import TSPShards.Lower.TFf.S0244
import TSPShards.Lower.TFf.S0245
import TSPShards.Lower.TFf.S0246
import TSPShards.Lower.TFf.S0247
import TSPShards.Lower.TFf.S0248
import TSPShards.Lower.TFf.S0249
import TSPShards.Lower.TFf.S0250
import TSPShards.Lower.TFf.S0251
import TSPShards.Lower.TFf.S0252
import TSPShards.Lower.TFf.S0253
import TSPShards.Lower.TFf.S0254
import TSPShards.Lower.TFf.S0255
import TSPShards.Lower.TFf.S0256
import TSPShards.Lower.TFf.S0257
import TSPShards.Lower.TFf.S0258
import TSPShards.Lower.TFf.S0259
import TSPShards.Lower.TFf.S0260
import TSPShards.Lower.TFf.S0261
import TSPShards.Lower.TFf.S0262
import TSPShards.Lower.TFf.S0263
import TSPShards.Lower.TFf.S0264
import TSPShards.Lower.TFf.S0265
import TSPShards.Lower.TFf.S0266
import TSPShards.Lower.TFf.S0267
import TSPShards.Lower.TFf.S0268
import TSPShards.Lower.TFf.S0269
import TSPShards.Lower.TFf.S0270
import TSPShards.Lower.TFf.S0271
import TSPShards.Lower.TFf.S0272
import TSPShards.Lower.TFf.S0273
import TSPShards.Lower.TFf.S0274
import TSPShards.Lower.TFf.S0275
import TSPShards.Lower.TFf.S0276
import TSPShards.Lower.TFf.S0277
import TSPShards.Lower.TFf.S0278
import TSPShards.Lower.TFf.S0279
import TSPShards.Lower.TFf.S0280
import TSPShards.Lower.TFf.S0281
import TSPShards.Lower.TFf.S0282
import TSPShards.Lower.TFf.S0283
import TSPShards.Lower.TFf.S0284
import TSPShards.Lower.TFf.S0285
import TSPShards.Lower.TFf.S0286
import TSPShards.Lower.TFf.S0287
import TSPShards.Lower.TFf.S0288
import TSPShards.Lower.TFf.S0289
import TSPShards.Lower.TFf.S0290
import TSPShards.Lower.TFf.S0291
import TSPShards.Lower.TFf.S0292
import TSPShards.Lower.TFf.S0293
import TSPShards.Lower.TFf.S0294
import TSPShards.Lower.TFf.S0295
import TSPShards.Lower.TFf.S0296
import TSPShards.Lower.TFf.S0297
import TSPShards.Lower.TFf.S0298
import TSPShards.Lower.TFf.S0299
import TSPShards.Lower.TFf.S0300
import TSPShards.Lower.TFf.S0301
import TSPShards.Lower.TFf.S0302
import TSPShards.Lower.TFf.S0303
import TSPShards.Lower.TFf.S0304
import TSPShards.Lower.TFf.S0305
import TSPShards.Lower.TFf.S0306
import TSPShards.Lower.TFf.S0307
import TSPShards.Lower.TFf.S0308
import TSPShards.Lower.TFf.S0309
import TSPShards.Lower.TFf.S0310
import TSPShards.Lower.TFf.S0311
import TSPShards.Lower.TFf.S0312
import TSPShards.Lower.TFf.S0313
import TSPShards.Lower.TFf.S0314
import TSPShards.Lower.TFf.S0315
import TSPShards.Lower.TFf.S0316
import TSPShards.Lower.TFf.S0317
import TSPShards.Lower.TFf.S0318
import TSPShards.Lower.TFf.S0319
import TSPShards.Lower.TFf.S0320
import TSPShards.Lower.TFf.S0321
import TSPShards.Lower.TFf.S0322
import TSPShards.Lower.TFf.S0323
import TSPShards.Lower.TFf.S0324
import TSPShards.Lower.TFf.S0325
import TSPShards.Lower.TFf.S0326
import TSPShards.Lower.TFf.S0327
import TSPShards.Lower.TFf.S0328
import TSPShards.Lower.TFf.S0329
import TSPShards.Lower.TFf.S0330
import TSPShards.Lower.TFf.S0331
import TSPShards.Lower.TFf.S0332
import TSPShards.Lower.TFf.S0333
import TSPShards.Lower.TFf.S0334
import TSPShards.Lower.TFf.S0335
import TSPShards.Lower.TFf.S0336
import TSPShards.Lower.TFf.S0337
import TSPShards.Lower.TFf.S0338
import TSPShards.Lower.TFf.S0339
import TSPShards.Lower.TFf.S0340
import TSPShards.Lower.TFf.S0341
import TSPShards.Lower.TFf.S0342
import TSPShards.Lower.TFf.S0343
import TSPShards.Lower.TFf.S0344
import TSPShards.Lower.TFf.S0345
import TSPShards.Lower.TFf.S0346
import TSPShards.Lower.TFf.S0347
import TSPShards.Lower.TFf.S0348
import TSPShards.Lower.TFf.S0349
import TSPShards.Lower.TFf.S0350
import TSPShards.Lower.TFf.S0351
import TSPShards.Lower.TFf.S0352
import TSPShards.Lower.TFf.S0353
import TSPShards.Lower.TFf.S0354
import TSPShards.Lower.TFf.S0355
import TSPShards.Lower.TFf.S0356
import TSPShards.Lower.TFf.S0357
import TSPShards.Lower.TFf.S0358
import TSPShards.Lower.TFf.S0359
import TSPShards.Lower.TFf.S0360
import TSPShards.Lower.TFf.S0361
import TSPShards.Lower.TFf.S0362
import TSPShards.Lower.TFf.S0363
import TSPShards.Lower.TFf.S0364
import TSPShards.Lower.TFf.S0365
import TSPShards.Lower.TFf.S0366
import TSPShards.Lower.TFf.S0367
import TSPShards.Lower.TFf.S0368
import TSPShards.Lower.TFf.S0369
import TSPShards.Lower.TFf.S0370
import TSPShards.Lower.TFf.S0371
import TSPShards.Lower.TFf.S0372
import TSPShards.Lower.TFf.S0373
import TSPShards.Lower.TFf.S0374
import TSPShards.Lower.TFf.S0375
import TSPShards.Lower.TFf.S0376
import TSPShards.Lower.TFf.S0377
import TSPShards.Lower.TFf.S0378
import TSPShards.Lower.TFf.S0379
import TSPShards.Lower.TFf.S0380
import TSPShards.Lower.TFf.S0381
import TSPShards.Lower.TFf.S0382
import TSPShards.Lower.TFf.S0383
import TSPShards.Lower.TFf.S0384
import TSPShards.Lower.TFf.S0385
import TSPShards.Lower.TFf.S0386
import TSPShards.Lower.TFf.S0387
import TSPShards.Lower.TFf.S0388
import TSPShards.Lower.TFf.S0389
import TSPShards.Lower.TFf.S0390
import TSPShards.Lower.TFf.S0391
import TSPShards.Lower.TFf.S0392
import TSPShards.Lower.TFf.S0393
import TSPShards.Lower.TFf.S0394
import TSPShards.Lower.TFf.S0395
import TSPShards.Lower.TFf.S0396
import TSPShards.Lower.TFf.S0397
import TSPShards.Lower.TFf.S0398
import TSPShards.Lower.TFf.S0399
import TSPShards.Lower.TFf.S0400
import TSPShards.Lower.TFf.S0401
import TSPShards.Lower.TFf.S0402
import TSPShards.Lower.TFf.S0403
import TSPShards.Lower.TFf.S0404
import TSPShards.Lower.TFf.S0405
import TSPShards.Lower.TFf.S0406
import TSPShards.Lower.TFf.S0407
import TSPShards.Lower.TFf.S0408
import TSPShards.Lower.TFf.S0409
import TSPShards.Lower.TFf.S0410
import TSPShards.Lower.TFf.S0411
import TSPShards.Lower.TFf.S0412
import TSPShards.Lower.TFf.S0413
import TSPShards.Lower.TFf.S0414
import TSPShards.Lower.TFf.S0415
import TSPShards.Lower.TFf.S0416
import TSPShards.Lower.TFf.S0417
import TSPShards.Lower.TFf.S0418
import TSPShards.Lower.TFf.S0419
import TSPShards.Lower.TFf.S0420
import TSPShards.Lower.TFf.S0421
import TSPShards.Lower.TFf.S0422
import TSPShards.Lower.TFf.S0423
import TSPShards.Lower.TFf.S0424
import TSPShards.Lower.TFf.S0425
import TSPShards.Lower.TFf.S0426
import TSPShards.Lower.TFf.S0427
import TSPShards.Lower.TFf.S0428
import TSPShards.Lower.TFf.S0429
import TSPShards.Lower.TFf.S0430
import TSPShards.Lower.TFf.S0431
import TSPShards.Lower.TFf.S0432
import TSPShards.Lower.TFf.S0433
import TSPShards.Lower.TFf.S0434
import TSPShards.Lower.TFf.S0435
import TSPShards.Lower.TFf.S0436
import TSPShards.Lower.TFf.S0437
import TSPShards.Lower.TFf.S0438
import TSPShards.Lower.TFf.S0439
import TSPShards.Lower.TFf.S0440
import TSPShards.Lower.TFf.S0441
import TSPShards.Lower.TFf.S0442
import TSPShards.Lower.TFf.S0443
import TSPShards.Lower.TFf.S0444
import TSPShards.Lower.TFf.S0445
import TSPShards.Lower.TFf.S0446
import TSPShards.Lower.TFf.S0447
import TSPShards.Lower.TFf.S0448
import TSPShards.Lower.TFf.S0449
import TSPShards.Lower.TFf.S0450
import TSPShards.Lower.TFf.S0451
import TSPShards.Lower.TFf.S0452
import TSPShards.Lower.TFf.S0453
import TSPShards.Lower.TFf.S0454
import TSPShards.Lower.TFf.S0455
import TSPShards.Lower.TFf.S0456
import TSPShards.Lower.TFf.S0457
import TSPShards.Lower.TFf.S0458
import TSPShards.Lower.TFf.S0459
import TSPShards.Lower.TFf.S0460
import TSPShards.Lower.TFf.S0461
import TSPShards.Lower.TFf.S0462
import TSPShards.Lower.TFf.S0463
import TSPShards.Lower.TFf.S0464
import TSPShards.Lower.TFf.S0465
import TSPShards.Lower.TFf.S0466
import TSPShards.Lower.TFf.S0467
import TSPShards.Lower.TFf.S0468
import TSPShards.Lower.TFf.S0469
import TSPShards.Lower.TFf.S0470
import TSPShards.Lower.TFf.S0471
import TSPShards.Lower.TFf.S0472
import TSPShards.Lower.TFf.S0473
import TSPShards.Lower.TFf.S0474
import TSPShards.Lower.TFf.S0475
import TSPShards.Lower.TFf.S0476
import TSPShards.Lower.TFf.S0477
import TSPShards.Lower.TFf.S0478
import TSPShards.Lower.TFf.S0479
import TSPShards.Lower.TFf.S0480
import TSPShards.Lower.TFf.S0481
import TSPShards.Lower.TFf.S0482
import TSPShards.Lower.TFf.S0483
import TSPShards.Lower.TFf.S0484
import TSPShards.Lower.TFf.S0485
import TSPShards.Lower.TFf.S0486
import TSPShards.Lower.TFf.S0487
import TSPShards.Lower.TFf.S0488
import TSPShards.Lower.TFf.S0489
import TSPShards.Lower.TFf.S0490
import TSPShards.Lower.TFf.S0491
import TSPShards.Lower.TFf.S0492
import TSPShards.Lower.TFf.S0493
import TSPShards.Lower.TFf.S0494
import TSPShards.Lower.TFf.S0495
import TSPShards.Lower.TFf.S0496
import TSPShards.Lower.TFf.S0497
import TSPShards.Lower.TFf.S0498
import TSPShards.Lower.TFf.S0499
import TSPShards.Lower.TFf.S0500
import TSPShards.Lower.TFf.S0501
import TSPShards.Lower.TFf.S0502
import TSPShards.Lower.TFf.S0503
import TSPShards.Lower.TFf.S0504
import TSPShards.Lower.TFf.S0505
import TSPShards.Lower.TFf.S0506
import TSPShards.Lower.TFf.S0507
import TSPShards.Lower.TFf.S0508
import TSPShards.Lower.TFf.S0509
import TSPShards.Lower.TFf.S0510
import TSPShards.Lower.TFf.S0511
import TSPShards.Lower.TFf.S0512
import TSPShards.Lower.TFf.S0513
import TSPShards.Lower.TFf.S0514
import TSPShards.Lower.TFf.S0515
import TSPShards.Lower.TFf.S0516
import TSPShards.Lower.TFf.S0517
import TSPShards.Lower.TFf.S0518
import TSPShards.Lower.TFf.S0519
import TSPShards.Lower.TFf.S0520
import TSPShards.Lower.TFf.S0521
import TSPShards.Lower.TFf.S0522
import TSPShards.Lower.TFf.S0523
import TSPShards.Lower.TFf.S0524
import TSPShards.Lower.TFf.S0525
import TSPShards.Lower.TFf.S0526
import TSPShards.Lower.TFf.S0527
import TSPShards.Lower.TFf.S0528
import TSPShards.Lower.TFf.S0529
import TSPShards.Lower.TFf.S0530
import TSPShards.Lower.TFf.S0531
import TSPShards.Lower.TFf.S0532
import TSPShards.Lower.TFf.S0533
import TSPShards.Lower.TFf.S0534
import TSPShards.Lower.TFf.S0535
import TSPShards.Lower.TFf.S0536
import TSPShards.Lower.TFf.S0537
import TSPShards.Lower.TFf.S0538
import TSPShards.Lower.TFf.S0539
import TSPShards.Lower.TFf.S0540
import TSPShards.Lower.TFf.S0541
import TSPShards.Lower.TFf.S0542
import TSPShards.Lower.TFf.S0543
import TSPShards.Lower.TFf.S0544
import TSPShards.Lower.TFf.S0545
import TSPShards.Lower.TFf.S0546
import TSPShards.Lower.TFf.S0547
import TSPShards.Lower.TFf.S0548
import TSPShards.Lower.TFf.S0549
import TSPShards.Lower.TFf.S0550
import TSPShards.Lower.TFf.S0551
import TSPShards.Lower.TFf.S0552
import TSPShards.Lower.TFf.S0553
import TSPShards.Lower.TFf.S0554
import TSPShards.Lower.TFf.S0555
import TSPShards.Lower.TFf.S0556
import TSPShards.Lower.TFf.S0557
import TSPShards.Lower.TFf.S0558
import TSPShards.Lower.TFf.S0559
import TSPShards.Lower.TFf.S0560
import TSPShards.Lower.TFf.S0561
import TSPShards.Lower.TFf.S0562
import TSPShards.Lower.TFf.S0563
import TSPShards.Lower.TFf.S0564
import TSPShards.Lower.TFf.S0565
import TSPShards.Lower.TFf.S0566
import TSPShards.Lower.TFf.S0567
import TSPShards.Lower.TFf.S0568
import TSPShards.Lower.TFf.S0569
import TSPShards.Lower.TFf.S0570
import TSPShards.Lower.TFf.S0571
import TSPShards.Lower.TFf.S0572
import TSPShards.Lower.TFf.S0573
import TSPShards.Lower.TFf.S0574
import TSPShards.Lower.TFf.S0575
import TSPShards.Lower.TFf.S0576
import TSPShards.Lower.TFf.S0577
import TSPShards.Lower.TFf.S0578
import TSPShards.Lower.TFf.S0579
import TSPShards.Lower.TFf.S0580
import TSPShards.Lower.TFf.S0581
import TSPShards.Lower.TFf.S0582
import TSPShards.Lower.TFf.S0583
import TSPShards.Lower.TFf.S0584
import TSPShards.Lower.TFf.S0585
import TSPShards.Lower.TFf.S0586
import TSPShards.Lower.TFf.S0587
import TSPShards.Lower.TFf.S0588
import TSPShards.Lower.TFf.S0589
import TSPShards.Lower.TFf.S0590
import TSPShards.Lower.TFf.S0591
import TSPShards.Lower.TFf.S0592
import TSPShards.Lower.TFf.S0593
import TSPShards.Lower.TFf.S0594
import TSPShards.Lower.TFf.S0595
import TSPShards.Lower.TFf.S0596
import TSPShards.Lower.TFf.S0597
import TSPShards.Lower.TFf.S0598
import TSPShards.Lower.TFf.S0599
import TSPShards.Lower.TFf.S0600
import TSPShards.Lower.TFf.S0601
import TSPShards.Lower.TFf.S0602
import TSPShards.Lower.TFf.S0603
import TSPShards.Lower.TFf.S0604
import TSPShards.Lower.TFf.S0605
import TSPShards.Lower.TFf.S0606
import TSPShards.Lower.TFf.S0607
import TSPShards.Lower.TFf.S0608
import TSPShards.Lower.TFf.S0609
import TSPShards.Lower.TFf.S0610
import TSPShards.Lower.TFf.S0611
import TSPShards.Lower.TFf.S0612
import TSPShards.Lower.TFf.S0613
import TSPShards.Lower.TFf.S0614
import TSPShards.Lower.TFf.S0615
import TSPShards.Lower.TFf.S0616
import TSPShards.Lower.TFf.S0617
import TSPShards.Lower.TFf.S0618
import TSPShards.Lower.TFf.S0619
import TSPShards.Lower.TFf.S0620
import TSPShards.Lower.TFf.S0621
import TSPShards.Lower.TFf.S0622
import TSPShards.Lower.TFf.S0623
import TSPShards.Lower.TFf.S0624
import TSPShards.Lower.TFf.S0625
import TSPShards.Lower.TFf.S0626
import TSPShards.Lower.TFf.S0627
import TSPShards.Lower.TFf.S0628
import TSPShards.Lower.TFf.S0629
import TSPShards.Lower.TFf.S0630
import TSPShards.Lower.TFf.S0631
import TSPShards.Lower.TFf.S0632
import TSPShards.Lower.TFf.S0633
import TSPShards.Lower.TFf.S0634
import TSPShards.Lower.TFf.S0635
import TSPShards.Lower.TFf.S0636
import TSPShards.Lower.TFf.S0637
import TSPShards.Lower.TFf.S0638
import TSPShards.Lower.TFf.S0639
import TSPShards.Lower.TFf.S0640
import TSPShards.Lower.TFf.S0641
import TSPShards.Lower.TFf.S0642
import TSPShards.Lower.TFf.S0643
import TSPShards.Lower.TFf.S0644
import TSPShards.Lower.TFf.S0645
import TSPShards.Lower.TFf.S0646
import TSPShards.Lower.TFf.S0647
import TSPShards.Lower.TFf.S0648
import TSPShards.Lower.TFf.S0649
import TSPShards.Lower.TFf.S0650
import TSPShards.Lower.TFf.S0651
import TSPShards.Lower.TFf.S0652
import TSPShards.Lower.TFf.S0653
import TSPShards.Lower.TFf.S0654
import TSPShards.Lower.TFf.S0655
import TSPShards.Lower.TFf.S0656
import TSPShards.Lower.TFf.S0657
import TSPShards.Lower.TFf.S0658
import TSPShards.Lower.TFf.S0659
import TSPShards.Lower.TFf.S0660
import TSPShards.Lower.TFf.S0661
import TSPShards.Lower.TFf.S0662
import TSPShards.Lower.TFf.S0663
import TSPShards.Lower.TFf.S0664
import TSPShards.Lower.TFf.S0665
import TSPShards.Lower.TFf.S0666
import TSPShards.Lower.TFf.S0667
import TSPShards.Lower.TFf.S0668
import TSPShards.Lower.TFf.S0669
import TSPShards.Lower.TFf.S0670
import TSPShards.Lower.TFf.S0671
import TSPShards.Lower.TFf.S0672
import TSPShards.Lower.TFf.S0673
import TSPShards.Lower.TFf.S0674
import TSPShards.Lower.TFf.S0675
import TSPShards.Lower.TFf.S0676
import TSPShards.Lower.TFf.S0677
import TSPShards.Lower.TFf.S0678
import TSPShards.Lower.TFf.S0679
import TSPShards.Lower.TFf.S0680
import TSPShards.Lower.TFf.S0681
import TSPShards.Lower.TFf.S0682
import TSPShards.Lower.TFf.S0683
import TSPShards.Lower.TFf.S0684
import TSPShards.Lower.TFf.S0685
import TSPShards.Lower.TFf.S0686
import TSPShards.Lower.TFf.S0687
import TSPShards.Lower.TFf.S0688
import TSPShards.Lower.TFf.S0689
import TSPShards.Lower.TFf.S0690
import TSPShards.Lower.TFf.S0691
import TSPShards.Lower.TFf.S0692
import TSPShards.Lower.TFf.S0693
import TSPShards.Lower.TFf.S0694
import TSPShards.Lower.TFf.S0695
import TSPShards.Lower.TFf.S0696
import TSPShards.Lower.TFf.S0697
import TSPShards.Lower.TFf.S0698
import TSPShards.Lower.TFf.S0699
import TSPShards.Lower.TFf.S0700
import TSPShards.Lower.TFf.S0701
import TSPShards.Lower.TFf.S0702
import TSPShards.Lower.TFf.S0703
import TSPShards.Lower.TFf.S0704
import TSPShards.Lower.TFf.S0705
import TSPShards.Lower.TFf.S0706
import TSPShards.Lower.TFf.S0707
import TSPShards.Lower.TFf.S0708
import TSPShards.Lower.TFf.S0709
import TSPShards.Lower.TFf.S0710
import TSPShards.Lower.TFf.S0711
import TSPShards.Lower.TFf.S0712
import TSPShards.Lower.TFf.S0713
import TSPShards.Lower.TFf.S0714
import TSPShards.Lower.TFf.S0715
import TSPShards.Lower.TFf.S0716
import TSPShards.Lower.TFf.S0717
import TSPShards.Lower.TFf.S0718
import TSPShards.Lower.TFf.S0719
import TSPShards.Lower.TFf.S0720
import TSPShards.Lower.TFf.S0721
import TSPShards.Lower.TFf.S0722
import TSPShards.Lower.TFf.S0723
import TSPShards.Lower.TFf.S0724
import TSPShards.Lower.TFf.S0725
import TSPShards.Lower.TFf.S0726
import TSPShards.Lower.TFf.S0727
import TSPShards.Lower.TFf.S0728
import TSPShards.Lower.TFf.S0729
import TSPShards.Lower.TFf.S0730
import TSPShards.Lower.TFf.S0731
import TSPShards.Lower.TFf.S0732
import TSPShards.Lower.TFf.S0733
import TSPShards.Lower.TFf.S0734
import TSPShards.Lower.TFf.S0735
import TSPShards.Lower.TFf.S0736
import TSPShards.Lower.TFf.S0737
import TSPShards.Lower.TFf.S0738
import TSPShards.Lower.TFf.S0739
import TSPShards.Lower.TFf.S0740
import TSPShards.Lower.TFf.S0741
import TSPShards.Lower.TFf.S0742
import TSPShards.Lower.TFf.S0743
import TSPShards.Lower.TFf.S0744
import TSPShards.Lower.TFf.S0745
import TSPShards.Lower.TFf.S0746
import TSPShards.Lower.TFf.S0747
import TSPShards.Lower.TFf.S0748
import TSPShards.Lower.TFf.S0749
import TSPShards.Lower.TFf.S0750
import TSPShards.Lower.TFf.S0751
import TSPShards.Lower.TFf.S0752
import TSPShards.Lower.TFf.S0753
import TSPShards.Lower.TFf.S0754
import TSPShards.Lower.TFf.S0755
import TSPShards.Lower.TFf.S0756
import TSPShards.Lower.TFf.S0757
import TSPShards.Lower.TFf.S0758
import TSPShards.Lower.TFf.S0759
import TSPShards.Lower.TFf.S0760
import TSPShards.Lower.TFf.S0761
import TSPShards.Lower.TFf.S0762
import TSPShards.Lower.TFf.S0763
import TSPShards.Lower.TFf.S0764
import TSPShards.Lower.TFf.S0765
import TSPShards.Lower.TFf.S0766
import TSPShards.Lower.TFf.S0767
import TSPShards.Lower.TFf.S0768
import TSPShards.Lower.TFf.S0769
import TSPShards.Lower.TFf.S0770
import TSPShards.Lower.TFf.S0771
import TSPShards.Lower.TFf.S0772
import TSPShards.Lower.TFf.S0773
import TSPShards.Lower.TFf.S0774
import TSPShards.Lower.TFf.S0775
import TSPShards.Lower.TFf.S0776
import TSPShards.Lower.TFf.S0777
import TSPShards.Lower.TFf.S0778
import TSPShards.Lower.TFf.S0779
import TSPShards.Lower.TFf.S0780
import TSPShards.Lower.TFf.S0781
import TSPShards.Lower.TFf.S0782
import TSPShards.Lower.TFf.S0783
import TSPShards.Lower.TFf.S0784
import TSPShards.Lower.TFf.S0785
import TSPShards.Lower.TFf.S0786
import TSPShards.Lower.TFf.S0787
import TSPShards.Lower.TFf.S0788
import TSPShards.Lower.TFf.S0789
import TSPShards.Lower.TFf.S0790
import TSPShards.Lower.TFf.S0791
import TSPShards.Lower.TFf.S0792
import TSPShards.Lower.TFf.S0793
import TSPShards.Lower.TFf.S0794
import TSPShards.Lower.TFf.S0795
import TSPShards.Lower.TFf.S0796
import TSPShards.Lower.TFf.S0797
import TSPShards.Lower.TFf.S0798
import TSPShards.Lower.TFf.S0799
import TSPShards.Lower.TFf.S0800
import TSPShards.Lower.TFf.S0801
import TSPShards.Lower.TFf.S0802
import TSPShards.Lower.TFf.S0803
import TSPShards.Lower.TFf.S0804
import TSPShards.Lower.TFf.S0805
import TSPShards.Lower.TFf.S0806
import TSPShards.Lower.TFf.S0807
import TSPShards.Lower.TFf.S0808
import TSPShards.Lower.TFf.S0809
import TSPShards.Lower.TFf.S0810
import TSPShards.Lower.TFf.S0811
import TSPShards.Lower.TFf.S0812
import TSPShards.Lower.TFf.S0813
import TSPShards.Lower.TFf.S0814
import TSPShards.Lower.TFf.S0815
import TSPShards.Lower.TFf.S0816
import TSPShards.Lower.TFf.S0817
import TSPShards.Lower.TFf.S0818
import TSPShards.Lower.TFf.S0819
import TSPShards.Lower.TFf.S0820
import TSPShards.Lower.TFf.S0821
import TSPShards.Lower.TFf.S0822
import TSPShards.Lower.TFf.S0823
import TSPShards.Lower.TFf.S0824
import TSPShards.Lower.TFf.S0825
import TSPShards.Lower.TFf.S0826
import TSPShards.Lower.TFf.S0827
import TSPShards.Lower.TFf.S0828
import TSPShards.Lower.TFf.S0829
import TSPShards.Lower.TFf.S0830
import TSPShards.Lower.TFf.S0831
import TSPShards.Lower.TFf.S0832
import TSPShards.Lower.TFf.S0833
import TSPShards.Lower.TFf.S0834
import TSPShards.Lower.TFf.S0835
import TSPShards.Lower.TFf.S0836
import TSPShards.Lower.TFf.S0837
import TSPShards.Lower.TFf.S0838
import TSPShards.Lower.TFf.S0839
import TSPShards.Lower.TFf.S0840
import TSPShards.Lower.TFf.S0841
import TSPShards.Lower.TFf.S0842
import TSPShards.Lower.TFf.S0843
import TSPShards.Lower.TFf.S0844
import TSPShards.Lower.TFf.S0845
import TSPShards.Lower.TFf.S0846
import TSPShards.Lower.TFf.S0847
import TSPShards.Lower.TFf.S0848
import TSPShards.Lower.TFf.S0849
import TSPShards.Lower.TFf.S0850
import TSPShards.Lower.TFf.S0851
import TSPShards.Lower.TFf.S0852
import TSPShards.Lower.TFf.S0853
import TSPShards.Lower.TFf.S0854
import TSPShards.Lower.TFf.S0855
import TSPShards.Lower.TFf.S0856
import TSPShards.Lower.TFf.S0857
import TSPShards.Lower.TFf.S0858
import TSPShards.Lower.TFf.S0859
import TSPShards.Lower.TFf.S0860
import TSPShards.Lower.TFf.S0861
import TSPShards.Lower.TFf.S0862
import TSPShards.Lower.TFf.S0863
import TSPShards.Lower.TFf.S0864
import TSPShards.Lower.TFf.S0865
import TSPShards.Lower.TFf.S0866
import TSPShards.Lower.TFf.S0867
import TSPShards.Lower.TFf.S0868
import TSPShards.Lower.TFf.S0869
import TSPShards.Lower.TFf.S0870
import TSPShards.Lower.TFf.S0871
import TSPShards.Lower.TFf.S0872
import TSPShards.Lower.TFf.S0873
import TSPShards.Lower.TFf.S0874
import TSPShards.Lower.TFf.S0875
import TSPShards.Lower.TFf.S0876
import TSPShards.Lower.TFf.S0877
import TSPShards.Lower.TFf.S0878
import TSPShards.Lower.TFf.S0879
import TSPShards.Lower.TFf.S0880
import TSPShards.Lower.TFf.S0881
import TSPShards.Lower.TFf.S0882
import TSPShards.Lower.TFf.S0883
import TSPShards.Lower.TFf.S0884
import TSPShards.Lower.TFf.S0885
import TSPShards.Lower.TFf.S0886
import TSPShards.Lower.TFf.S0887
import TSPShards.Lower.TFf.S0888
import TSPShards.Lower.TFf.S0889
import TSPShards.Lower.TFf.S0890
import TSPShards.Lower.TFf.S0891
import TSPShards.Lower.TFf.S0892
import TSPShards.Lower.TFf.S0893
import TSPShards.Lower.TFf.S0894
import TSPShards.Lower.TFf.S0895
import TSPShards.Lower.TFf.S0896
import TSPShards.Lower.TFf.S0897
import TSPShards.Lower.TFf.S0898
import TSPShards.Lower.TFf.S0899
import TSPShards.Lower.TFf.S0900
import TSPShards.Lower.TFf.S0901
import TSPShards.Lower.TFf.S0902
import TSPShards.Lower.TFf.S0903
import TSPShards.Lower.TFf.S0904
import TSPShards.Lower.TFf.S0905
import TSPShards.Lower.TFf.S0906
import TSPShards.Lower.TFf.S0907
import TSPShards.Lower.TFf.S0908
import TSPShards.Lower.TFf.S0909
import TSPShards.Lower.TFf.S0910
import TSPShards.Lower.TFf.S0911
import TSPShards.Lower.TFf.S0912
import TSPShards.Lower.TFf.S0913
import TSPShards.Lower.TFf.S0914
import TSPShards.Lower.TFf.S0915
import TSPShards.Lower.TFf.S0916
import TSPShards.Lower.TFf.S0917
import TSPShards.Lower.TFf.S0918
import TSPShards.Lower.TFf.S0919
import TSPShards.Lower.TFf.S0920
import TSPShards.Lower.TFf.S0921
import TSPShards.Lower.TFf.S0922
import TSPShards.Lower.TFf.S0923
import TSPShards.Lower.TFf.S0924
import TSPShards.Lower.TFf.S0925
import TSPShards.Lower.TFf.S0926
import TSPShards.Lower.TFf.S0927
import TSPShards.Lower.TFf.S0928
import TSPShards.Lower.TFf.S0929
import TSPShards.Lower.TFf.S0930
import TSPShards.Lower.TFf.S0931
import TSPShards.Lower.TFf.S0932
import TSPShards.Lower.TFf.S0933
import TSPShards.Lower.TFf.S0934
import TSPShards.Lower.TFf.S0935
import TSPShards.Lower.TFf.S0936
import TSPShards.Lower.TFf.S0937
import TSPShards.Lower.TFf.S0938
import TSPShards.Lower.TFf.S0939
import TSPShards.Lower.TFf.S0940
import TSPShards.Lower.TFf.S0941
import TSPShards.Lower.TFf.S0942
import TSPShards.Lower.TFf.S0943
import TSPShards.Lower.TFf.S0944
import TSPShards.Lower.TFf.S0945
import TSPShards.Lower.TFf.S0946
import TSPShards.Lower.TFf.S0947
import TSPShards.Lower.TFf.S0948
import TSPShards.Lower.TFf.S0949
import TSPShards.Lower.TFf.S0950
import TSPShards.Lower.TFf.S0951
import TSPShards.Lower.TFf.S0952
import TSPShards.Lower.TFf.S0953
import TSPShards.Lower.TFf.S0954
import TSPShards.Lower.TFf.S0955
import TSPShards.Lower.TFf.S0956
import TSPShards.Lower.TFf.S0957
import TSPShards.Lower.TFf.S0958
import TSPShards.Lower.TFf.S0959
import TSPShards.Lower.TFf.S0960
import TSPShards.Lower.TFf.S0961
import TSPShards.Lower.TFf.S0962
import TSPShards.Lower.TFf.S0963
import TSPShards.Lower.TFf.S0964
import TSPShards.Lower.TFf.S0965
import TSPShards.Lower.TFf.S0966
import TSPShards.Lower.TFf.S0967
import TSPShards.Lower.TFf.S0968
import TSPShards.Lower.TFf.S0969
import TSPShards.Lower.TFf.S0970
import TSPShards.Lower.TFf.S0971
import TSPShards.Lower.TFf.S0972
import TSPShards.Lower.TFf.S0973
import TSPShards.Lower.TFf.S0974
import TSPShards.Lower.TFf.S0975
import TSPShards.Lower.TFf.S0976
import TSPShards.Lower.TFf.S0977
import TSPShards.Lower.TFf.S0978
import TSPShards.Lower.TFf.S0979
import TSPShards.Lower.TFf.S0980
import TSPShards.Lower.TFf.S0981
import TSPShards.Lower.TFf.S0982
import TSPShards.Lower.TFf.S0983
import TSPShards.Lower.TFf.S0984
import TSPShards.Lower.TFf.S0985
import TSPShards.Lower.TFf.S0986
import TSPShards.Lower.TFf.S0987
import TSPShards.Lower.TFf.S0988
import TSPShards.Lower.TFf.S0989
import TSPShards.Lower.TFf.S0990
import TSPShards.Lower.TFf.S0991
import TSPShards.Lower.TFf.S0992
import TSPShards.Lower.TFf.S0993
import TSPShards.Lower.TFf.S0994
import TSPShards.Lower.TFf.S0995
import TSPShards.Lower.TFf.S0996
import TSPShards.Lower.TFf.S0997
import TSPShards.Lower.TFf.S0998
import TSPShards.Lower.TFf.S0999
import TSPShards.Lower.TFf.S1000
import TSPShards.Lower.TFf.S1001
import TSPShards.Lower.TFf.S1002
import TSPShards.Lower.TFf.S1003
import TSPShards.Lower.TFf.S1004
import TSPShards.Lower.TFf.S1005
import TSPShards.Lower.TFf.S1006
import TSPShards.Lower.TFf.S1007
import TSPShards.Lower.TFf.S1008
import TSPShards.Lower.TFf.S1009
import TSPShards.Lower.TFf.S1010
import TSPShards.Lower.T2Rh10.S00
import TSPShards.Lower.T2Rh10.S01
import TSPShards.Lower.T2Rh10.S02
import TSPShards.Lower.T2Rh10.S03
import TSPShards.Lower.T2Rh10.S04
import TSPShards.Lower.T2Rh10.S05
import TSPShards.Lower.T2Rh10.S06
import TSPShards.Lower.T2Rh10.S07
import TSPShards.Lower.T2Rh10.S08
import TSPShards.Lower.T2Rh10.S09
import TSPShards.Lower.T2Rh10.S10
import TSPShards.Lower.T2Rh10.S11
import TSPShards.Lower.T2Rh10.S12
import TSPShards.Lower.T2Rh10.S13
import TSPShards.Lower.T2Rh10.S14
import TSPShards.Lower.T2Rh10.S15
import TSPShards.Lower.T2Rh10.S16
import TSPShards.Lower.T2Rh10.S17
import TSPShards.Lower.T2Rh10.S18
import TSPShards.Lower.T2Rh10.S19
import TSPShards.Lower.T2Rh10.S20
import TSPShards.Lower.T2Rh10.S21
import TSPShards.Lower.T2Rh10.S22
import TSPShards.Lower.T2Rh10.S23
import TSPShards.Lower.T2Rh10.S24
import TSPShards.Lower.T2Rh10.S25
import TSPShards.Lower.T2Rh10.S26
import TSPShards.Lower.T2Rh10.S27
import TSPShards.Lower.T2Rh10.S28
import TSPShards.Lower.T2Rh10.S29
import TSPShards.Lower.T2Rh10.S30
import TSPShards.Lower.T2Rh10.S31
import TSPShards.Lower.T2Rh10.S32
import TSPShards.Lower.T2Rh10.S33
import TSPShards.Lower.T2Rh10.S34
import TSPShards.Lower.T2Rh10.S35
import TSPShards.Lower.T2Rh10.S36
import TSPShards.Lower.T2Rh10.S37
import TSPShards.Lower.T2Rh10.S38
import TSPShards.Lower.T2Rh10.S39
import TSPShards.Lower.T2Rh10.S40
import TSPShards.Lower.T2Rh10.S41
import TSPShards.Lower.T2Rh10.S42
import TSPShards.Lower.T2Rh10.S43
import TSPShards.Lower.T2Rh10.S44
import TSPShards.Lower.T2Rh10.S45
import TSPShards.Lower.T2Rh10.S46
import TSPShards.Lower.T2Rh10.S47
import TSPShards.Lower.T2Rh10.S48
import TSPShards.Lower.T2Rh10.S49
import TSPShards.Lower.T2Rh10.S50
import TSPShards.Lower.T2Rh10.S51
import TSPShards.Lower.T2Rh10.S52
import TSPShards.Lower.T2Rh10.S53
import TSPShards.Lower.T2Rh10.S54
import TSPShards.Lower.T2Rh10.S55
import TSPShards.Lower.T2Rh10.S56
import TSPShards.Lower.T2Rh10.S57
import TSPShards.Lower.T2Rh10.S58
import TSPShards.Lower.T2Rh10.S59
import TSPShards.Lower.T2Rh10.S60
import TSPShards.Lower.T2Rh10.S61
import TSPShards.Lower.T2Rh10.S62
import TSPShards.Lower.T2Rh10.S63
import TSPShards.Lower.T2Rh10.S64
import TSPShards.Lower.T2Rh10.S65
import TSPShards.Lower.T2Rh10.S66
import TSPShards.Lower.T2Rh10.S67
import TSPShards.Lower.T2Rh10.S68
import TSPShards.Lower.T2Rh10.S69
import TSPShards.Lower.T2Rh10.S70
import TSPShards.Lower.T2Rh10.S71
import TSPShards.Lower.T2Rh10.S72
import TSPShards.Lower.T2Rh10.S73
import TSPShards.Lower.T2Rh10.S74
import TSPShards.Lower.T2Rh10.S75
import TSPShards.Lower.T2Rh10.S76
import TSPShards.Lower.T2Rh10.S77
import TSPShards.Lower.T2Rh10.S78
import TSPShards.Lower.T2Rh10.S79
import TSPShards.Lower.T2Rh10.S80
import TSPShards.Lower.T2Rh10.S81
import TSPShards.Lower.T2Rh10.S82
import TSPShards.Lower.T2Rh10.S83
import TSPShards.Lower.T2Rh10.S84
import TSPShards.Lower.T2Rh10.S85
import TSPShards.Lower.T2Rh10.S86
import TSPShards.Lower.T2Rh10.S87
import TSPShards.Lower.T2Rh10.S88
import TSPShards.Lower.T2Rh10.S89
import TSPShards.Lower.T2Rh10.S90
import TSPShards.Lower.T2Rh10.S91
import TSPShards.Lower.T2Rh10.S92
import TSPShards.Lower.T2Rh10.S93
import TSPShards.Lower.T2Rh10.S94
import TSPShards.Lower.T3Bh9.S000
import TSPShards.Lower.T3Bh9.S001
import TSPShards.Lower.T3Bh9.S002
import TSPShards.Lower.T3Bh9.S003
import TSPShards.Lower.T3Bh9.S004
import TSPShards.Lower.T3Bh9.S005
import TSPShards.Lower.T3Bh9.S006
import TSPShards.Lower.T3Bh9.S007
import TSPShards.Lower.T3Bh9.S008
import TSPShards.Lower.T3Bh9.S009
import TSPShards.Lower.T3Bh9.S010
import TSPShards.Lower.T3Bh9.S011
import TSPShards.Lower.T3Bh9.S012
import TSPShards.Lower.T3Bh9.S013
import TSPShards.Lower.T3Bh9.S014
import TSPShards.Lower.T3Bh9.S015
import TSPShards.Lower.T3Bh9.S016
import TSPShards.Lower.T3Bh9.S017
import TSPShards.Lower.T3Bh9.S018
import TSPShards.Lower.T3Bh9.S019
import TSPShards.Lower.T3Bh9.S020
import TSPShards.Lower.T3Bh9.S021
import TSPShards.Lower.T3Bh9.S022
import TSPShards.Lower.T3Bh9.S023
import TSPShards.Lower.T3Bh9.S024
import TSPShards.Lower.T3Bh9.S025
import TSPShards.Lower.T3Bh9.S026
import TSPShards.Lower.T3Bh9.S027
import TSPShards.Lower.T3Bh9.S028
import TSPShards.Lower.T3Bh9.S029
import TSPShards.Lower.T3Bh9.S030
import TSPShards.Lower.T3Bh9.S031
import TSPShards.Lower.T3Bh9.S032
import TSPShards.Lower.T3Bh9.S033
import TSPShards.Lower.T3Bh9.S034
import TSPShards.Lower.T3Bh9.S035
import TSPShards.Lower.T3Bh9.S036
import TSPShards.Lower.T3Bh9.S037
import TSPShards.Lower.T3Bh9.S038
import TSPShards.Lower.T3Bh9.S039
import TSPShards.Lower.T3Bh9.S040
import TSPShards.Lower.T3Bh9.S041
import TSPShards.Lower.T3Bh9.S042
import TSPShards.Lower.T3Bh9.S043
import TSPShards.Lower.T3Bh9.S044
import TSPShards.Lower.T3Bh9.S045
import TSPShards.Lower.T3Bh9.S046
import TSPShards.Lower.T3Bh9.S047
import TSPShards.Lower.T3Bh9.S048
import TSPShards.Lower.T3Bh9.S049
import TSPShards.Lower.T3Bh9.S050
import TSPShards.Lower.T3Bh9.S051
import TSPShards.Lower.T3Bh9.S052
import TSPShards.Lower.T3Bh9.S053
import TSPShards.Lower.T3Bh9.S054
import TSPShards.Lower.T3Bh9.S055
import TSPShards.Lower.T3Bh9.S056
import TSPShards.Lower.T3Bh9.S057
import TSPShards.Lower.T3Bh9.S058
import TSPShards.Lower.T3Bh9.S059
import TSPShards.Lower.T3Bh9.S060
import TSPShards.Lower.T3Bh9.S061
import TSPShards.Lower.T3Bh9.S062
import TSPShards.Lower.T3Bh9.S063
import TSPShards.Lower.T3Bh9.S064
import TSPShards.Lower.T3Bh9.S065
import TSPShards.Lower.T3Bh9.S066
import TSPShards.Lower.T3Bh9.S067
import TSPShards.Lower.T3Bh9.S068
import TSPShards.Lower.T3Bh9.S069
import TSPShards.Lower.T3Bh9.S070
import TSPShards.Lower.T3Bh9.S071
import TSPShards.Lower.T3Bh9.S072
import TSPShards.Lower.T3Bh9.S073
import TSPShards.Lower.T3Bh9.S074
import TSPShards.Lower.T3Bh9.S075
import TSPShards.Lower.T3Bh9.S076
import TSPShards.Lower.T3Bh9.S077
import TSPShards.Lower.T3Bh9.S078
import TSPShards.Lower.T3Bh9.S079
import TSPShards.Lower.T3Bh9.S080
import TSPShards.Lower.T3Bh9.S081
import TSPShards.Lower.T3Bh9.S082
import TSPShards.Lower.T3Bh9.S083
import TSPShards.Lower.T3Bh9.S084
import TSPShards.Lower.T3Bh9.S085
import TSPShards.Lower.T3Bh9.S086
import TSPShards.Lower.T3Bh9.S087
import TSPShards.Lower.T3Bh9.S088
import TSPShards.Lower.T3Bh9.S089
import TSPShards.Lower.T3Bh9.S090
import TSPShards.Lower.T3Bh9.S091
import TSPShards.Lower.T3Bh9.S092
import TSPShards.Lower.T3Bh9.S093
import TSPShards.Lower.T3Bh9.S094
import TSPShards.Lower.T3Bh9.S095
import TSPShards.Lower.T3Bh9.S096
import TSPShards.Lower.T3Bh9.S097
import TSPShards.Lower.T3Bh9.S098
import TSPShards.Lower.T3Bh9.S099
import TSPShards.Lower.T3Bh9.S100
import TSPShards.Lower.T3Bh9.S101
import TSPShards.Lower.T3Bh9.S102
import TSPShards.Lower.T3Bh9.S103
import TSPShards.Lower.T3Bh9.S104
import TSPShards.Lower.T3Bh9.S105
import TSPShards.Lower.T3Bh9.S106
import TSPShards.Lower.T3Bh9.S107
import TSPShards.Lower.T3Bh9.S108
import TSPShards.Lower.T3Bh9.S109
import TSPShards.Lower.T3Bh9.S110
import TSPShards.Lower.T3Bh9.S111
import TSPShards.Lower.T3Bh9.S112
import TSPShards.Lower.T3Bh9.S113
import TSPShards.Lower.T3Bh9.S114
import TSPShards.Lower.T3Bh9.S115
import TSPShards.Lower.T3Bh9.S116
import TSPShards.Lower.T3Bh9.S117
import TSPShards.Lower.T3Bh9.S118
import TSPShards.Lower.T3Bh9.S119
import TSPShards.Lower.T3Bh9.S120
import TSPShards.Lower.T3Bh9.S121
import TSPShards.Lower.T3Bh9.S122
import TSPShards.Lower.T3Bh9.S123
import TSPShards.Lower.T3Bh9.S124
import TSPShards.Lower.T3Bh9.S125
import TSPShards.Lower.T3Bh9.S126
import TSPShards.Lower.T3Bh9.S127
import TSPShards.Lower.T3Bh9.S128
import TSPShards.Lower.T3Bh9.S129
import TSPShards.Lower.T3Bh9.S130
import TSPShards.Lower.T3Bh9.S131
import TSPShards.Lower.T3Bh9.S132
import TSPShards.Lower.T3Bh9.S133
import TSPShards.Lower.T3Bh9.S134
import TSPShards.Lower.T3Bh9.S135
import TSPShards.Lower.T3Bh9.S136
import TSPShards.Lower.T3Bh9.S137
import TSPShards.Lower.T3Bh9.S138
import TSPShards.Lower.T3Bh9.S139
import TSPShards.Lower.T3Bh9.S140
import TSPShards.Lower.T3Bh9.S141
import TSPShards.Lower.T3Bh9.S142
import TSPShards.Lower.T3Bh9.S143
import TSPShards.Lower.T3Bh9.S144
import TSPShards.Lower.T3Bh9.S145
import TSPShards.Lower.T3Bh9.S146
import TSPShards.Lower.T3Bh9.S147
import TSPShards.Lower.T3Bh9.S148
import TSPShards.Lower.T3Bh9.S149
import TSPShards.Lower.T3Bh9.S150
import TSPShards.Lower.T3Bh9.S151
import TSPShards.Lower.T3Bh9.S152
import TSPShards.Lower.T3Bh9.S153
import TSPShards.Lower.T3Bh9.S154
import TSPShards.Lower.T3Bh9.S155
import TSPShards.Lower.T3Bh9.S156
import TSPShards.Lower.T3Bh9.S157
import TSPShards.Lower.T3Bh9.S158
import TSPShards.Lower.T3Bh9.S159
import TSPShards.Lower.T3Bh9.S160
import TSPShards.Lower.T3Bh9.S161
import TSPShards.Lower.T3Bh9.S162
import TSPShards.Lower.T3Bh9.S163
import TSPShards.Lower.T3Bh9.S164
import TSPShards.Lower.T3Bh9.S165
import TSPShards.Lower.T3Bh9.S166
import TSPShards.Lower.T3Bh9.S167
import TSPShards.Lower.T3Bh9.S168
import TSPShards.Lower.T3Bh9.S169
import TSPShards.Lower.T3Bh9.S170
import TSPShards.Lower.T3Bh9.S171
import TSPShards.Lower.T3Bh9.S172
import TSPShards.Lower.T3Bh9.S173
import TSPShards.Lower.T3Bh9.S174
import TSPShards.Lower.T3Bh9.S175
import TSPShards.Lower.T3Bh9.S176
import TSPShards.Lower.T3Bh9.S177
import TSPShards.Lower.T3Bh9.S178
import TSPShards.Lower.T3Bh9.S179
import TSPShards.Lower.T3Bh9.S180
import TSPShards.Lower.T3Bh9.S181
import TSPShards.Lower.T3Bh9.S182
import TSPShards.Lower.T3Bh9.S183
import TSPShards.Lower.T3Bh9.S184
import TSPShards.Lower.T3Bh9.S185
import TSPShards.Lower.T3Bh9.S186
import TSPShards.Lower.T3Bh9.S187
import TSPShards.Lower.T3Bh9.S188
import TSPShards.Lower.T3Bh9.S189
import TSPShards.Lower.T3Bh9.S190
import TSPShards.Lower.T3Bh9.S191
import TSPShards.Lower.T3Bh9.S192
import TSPShards.Lower.T3Bh9.S193
import TSPShards.Lower.T3Bh9.S194
import TSPShards.Lower.T3Bh9.S195
import TSPShards.Lower.T3Bh9.S196
import TSPShards.Lower.T3Bh9.S197
import TSPShards.Lower.T3Bh9.S198
import TSPShards.Lower.T3Bh9.S199
import TSPShards.Lower.T3Bh9.S200
import TSPShards.Lower.T3Bh9.S201
import TSPShards.Lower.T3Bh9.S202
import TSPShards.Lower.T3Bh9.S203
import TSPShards.Lower.T3Bh9.S204
import TSPShards.Lower.T3Bh9.S205
import TSPShards.Lower.T3Bh9.S206
import TSPShards.Lower.T3Bh9.S207
import TSPShards.Lower.T3Bh9.S208
import TSPShards.Lower.T3Bh9.S209
import TSPShards.Lower.T3Bh9.S210
import TSPShards.Lower.T3Bh9.S211
import TSPShards.Lower.T3Bh9.S212
import TSPShards.Lower.T3Bh9.S213
import TSPShards.Lower.T3Bh9.S214
import TSPShards.Lower.T3Bh9.S215
import TSPShards.Lower.T3Bh9.S216
import TSPShards.Lower.T3Bh9.S217
import TSPShards.Lower.T3Bh9.S218
import TSPShards.Lower.T3Bh9.S219
import TSPShards.Lower.T3Bh9.S220
import TSPShards.Lower.T3Bh9.S221
import TSPShards.Lower.T3Bh9.S222
import TSPShards.Lower.T3Bh9.S223
import TSPShards.Lower.T3Bh9.S224
import TSPShards.Lower.T3Bh9.S225
import TSPShards.Lower.T3Bh9.S226
import TSPShards.Lower.T3Bh9.S227
import TSPShards.Lower.T3Bh9.S228
import TSPShards.Lower.T3Bh9.S229
import TSPShards.Lower.T3Bh9.S230
import TSPShards.Lower.T3Bh9.S231
import TSPShards.Lower.T3Bh9.S232
import TSPShards.Lower.T3Bh9.S233
import TSPShards.Lower.T3Bh9.S234
import TSPShards.Lower.T3Bh9.S235
import TSPShards.Lower.T3Bh9.S236
import TSPShards.Lower.T3Bh9.S237
import TSPShards.Lower.T3Bh9.S238
import TSPShards.Lower.T3Bh9.S239
import TSPShards.Lower.T3Bh9.S240
import TSPShards.Lower.T3Bh9.S241
import TSPShards.Lower.T3Bh9.S242
import TSPShards.Lower.T3Bh9.S243
import TSPShards.Lower.T3Bh9.S244
import TSPShards.Lower.T3Bh9.S245
import TSPShards.Lower.T3Bh9.S246
import TSPShards.Lower.T3Bh9.S247
import TSPShards.Lower.T3Bh9.S248
import TSPShards.Lower.T3Bh9.S249
import TSPShards.Lower.T3Bh9.S250
import TSPShards.Lower.T3Bh9.S251
import TSPShards.Lower.T3Bh9.S252
import TSPShards.Lower.T3Bh9.S253
import TSPShards.Lower.Ah8.S00
import TSPShards.Lower.Ah8.S01
import TSPShards.Lower.Ah8.S02
import TSPShards.Lower.Ah8.S03
import TSPShards.Lower.Ah8.S04
import TSPShards.Lower.Ah8.S05
import TSPShards.Lower.Ah8.S06
import TSPShards.Lower.Ah8.S07
import TSPShards.Lower.Ah8.S08
import TSPShards.Lower.Ah8.S09
import TSPShards.Lower.Ah8.S10
import TSPShards.Lower.Ah8.S11
import TSPShards.Lower.Ah8.S12
import TSPShards.Lower.Ah8.S13
import TSPShards.Lower.Ah8.S14
import TSPShards.Lower.Ah8.S15
import TSPShards.Lower.Ah8.S16
import TSPShards.Lower.Ah8.S17
import TSPShards.Lower.Ah8.S18
import TSPShards.Lower.MQh6.S000
import TSPShards.Lower.MQh6.S001
import TSPShards.Lower.MQh6.S002
import TSPShards.Lower.MQh6.S003
import TSPShards.Lower.MQh6.S004
import TSPShards.Lower.MQh6.S005
import TSPShards.Lower.MQh6.S006
import TSPShards.Lower.MQh6.S007
import TSPShards.Lower.MQh6.S008
import TSPShards.Lower.MQh6.S009
import TSPShards.Lower.MQh6.S010
import TSPShards.Lower.MQh6.S011
import TSPShards.Lower.MQh6.S012
import TSPShards.Lower.MQh6.S013
import TSPShards.Lower.MQh6.S014
import TSPShards.Lower.MQh6.S015
import TSPShards.Lower.MQh6.S016
import TSPShards.Lower.MQh6.S017
import TSPShards.Lower.MQh6.S018
import TSPShards.Lower.MQh6.S019
import TSPShards.Lower.MQh6.S020
import TSPShards.Lower.MQh6.S021
import TSPShards.Lower.MQh6.S022
import TSPShards.Lower.MQh6.S023
import TSPShards.Lower.MQh6.S024
import TSPShards.Lower.MQh6.S025
import TSPShards.Lower.MQh6.S026
import TSPShards.Lower.MQh6.S027
import TSPShards.Lower.MQh6.S028
import TSPShards.Lower.MQh6.S029
import TSPShards.Lower.MQh6.S030
import TSPShards.Lower.MQh6.S031
import TSPShards.Lower.MQh6.S032
import TSPShards.Lower.MQh6.S033
import TSPShards.Lower.MQh6.S034
import TSPShards.Lower.MQh6.S035
import TSPShards.Lower.MQh6.S036
import TSPShards.Lower.MQh6.S037
import TSPShards.Lower.MQh6.S038
import TSPShards.Lower.MQh6.S039
import TSPShards.Lower.MQh6.S040
import TSPShards.Lower.MQh6.S041
import TSPShards.Lower.MQh6.S042
import TSPShards.Lower.MQh6.S043
import TSPShards.Lower.MQh6.S044
import TSPShards.Lower.MQh6.S045
import TSPShards.Lower.MQh6.S046
import TSPShards.Lower.MQh6.S047
import TSPShards.Lower.MQh6.S048
import TSPShards.Lower.MQh6.S049
import TSPShards.Lower.MQh6.S050
import TSPShards.Lower.MQh6.S051
import TSPShards.Lower.MQh6.S052
import TSPShards.Lower.MQh6.S053
import TSPShards.Lower.MQh6.S054
import TSPShards.Lower.MQh6.S055
import TSPShards.Lower.MQh6.S056
import TSPShards.Lower.MQh6.S057
import TSPShards.Lower.MQh6.S058
import TSPShards.Lower.MQh6.S059
import TSPShards.Lower.MQh6.S060
import TSPShards.Lower.MQh6.S061
import TSPShards.Lower.MQh6.S062
import TSPShards.Lower.MQh6.S063
import TSPShards.Lower.MQh6.S064
import TSPShards.Lower.MQh6.S065
import TSPShards.Lower.MQh6.S066
import TSPShards.Lower.MQh6.S067
import TSPShards.Lower.MQh6.S068
import TSPShards.Lower.MQh6.S069
import TSPShards.Lower.MQh6.S070
import TSPShards.Lower.MQh6.S071
import TSPShards.Lower.MQh6.S072
import TSPShards.Lower.MQh6.S073
import TSPShards.Lower.MQh6.S074
import TSPShards.Lower.MQh6.S075
import TSPShards.Lower.MQh6.S076
import TSPShards.Lower.MQh6.S077
import TSPShards.Lower.MQh6.S078
import TSPShards.Lower.MQh6.S079
import TSPShards.Lower.MQh6.S080
import TSPShards.Lower.MQh6.S081
import TSPShards.Lower.MQh6.S082
import TSPShards.Lower.MQh6.S083
import TSPShards.Lower.MQh6.S084
import TSPShards.Lower.MQh6.S085
import TSPShards.Lower.MQh6.S086
import TSPShards.Lower.MQh6.S087
import TSPShards.Lower.MQh6.S088
import TSPShards.Lower.MQh6.S089
import TSPShards.Lower.MQh6.S090
import TSPShards.Lower.MQh6.S091
import TSPShards.Lower.MQh6.S092
import TSPShards.Lower.MQh6.S093
import TSPShards.Lower.MQh6.S094
import TSPShards.Lower.MQh6.S095
import TSPShards.Lower.MQh6.S096
import TSPShards.Lower.MQh6.S097
import TSPShards.Lower.MQh6.S098
import TSPShards.Lower.MQh6.S099
import TSPShards.Lower.MQh6.S100
import TSPShards.Lower.MQh6.S101
import TSPShards.Lower.MQh6.S102
import TSPShards.Lower.MQh6.S103
import TSPShards.Lower.MQh6.S104
import TSPShards.Lower.MQh6.S105
import TSPShards.Lower.MQh6.S106
import TSPShards.Lower.MQh6.S107
import TSPShards.Lower.MQh6.S108
import TSPShards.Lower.MQh6.S109
import TSPShards.Lower.MQh6.S110
import TSPShards.Lower.MQh6.S111
import TSPShards.Lower.MQh6.S112
import TSPShards.Lower.MQh6.S113
import TSPShards.Lower.MQh6.S114
import TSPShards.Lower.MQh6.S115
import TSPShards.Lower.MQh6.S116
import TSPShards.Lower.MQh6.S117
import TSPShards.Lower.MQh6.S118
import TSPShards.Lower.MQh6.S119
import TSPShards.Lower.MQh6.S120
import TSPShards.Lower.MQh6.S121
import TSPShards.Lower.MQh6.S122
import TSPShards.Lower.MQh6.S123
import TSPShards.Lower.MQh6.S124
import TSPShards.Lower.MQh6.S125
import TSPShards.Lower.MQh6.S126
import TSPShards.Lower.MQh6.S127
import TSPShards.Lower.MQh6.S128
import TSPShards.Lower.MQh6.S129
import TSPShards.Lower.MQh6.S130
import TSPShards.Lower.MQh6.S131
import TSPShards.Lower.MQh6.S132
import TSPShards.Lower.MQh6.S133
import TSPShards.Lower.MQh6.S134
import TSPShards.Lower.MQh6.S135
import TSPShards.Lower.MQh6.S136
import TSPShards.Lower.MQh6.S137
import TSPShards.Lower.MQh6.S138
import TSPShards.Lower.MQh6.S139
import TSPShards.Lower.MQh6.S140
import TSPShards.Lower.MQh6.S141
import TSPShards.Lower.MQh6.S142
import TSPShards.Lower.MQh6.S143
import TSPShards.Lower.MQh6.S144
import TSPShards.Lower.MQh6.S145
import TSPShards.Lower.MQh6.S146
import TSPShards.Lower.MQh6.S147
import TSPShards.Lower.MQh6.S148
import TSPShards.Lower.MQh6.S149
import TSPShards.Lower.MQh6.S150
import TSPShards.Lower.MQh6.S151
import TSPShards.Lower.MQh6.S152
import TSPShards.Lower.MQh6.S153
import TSPShards.Lower.MQh6.S154
import TSPShards.Lower.MQh6.S155
import TSPShards.Lower.MQh6.S156
import TSPShards.Lower.MQh6.S157
import TSPShards.Lower.MQh6.S158
import TSPShards.Lower.MQh6.S159
import TSPShards.Lower.MQh6.S160
import TSPShards.Lower.MQh6.S161
import TSPShards.Lower.MQh6.S162
import TSPShards.Lower.MQh6.S163
import TSPShards.Lower.MQh6.S164
import TSPShards.Lower.MQh6.S165
import TSPShards.Lower.MQh6.S166
import TSPShards.Lower.MQh6.S167
import TSPShards.Lower.MQh6.S168
import TSPShards.Lower.MQh6.S169
import TSPShards.Lower.MQh6.S170
import TSPShards.Lower.MQh6.S171
import TSPShards.Lower.MQh6.S172
import TSPShards.Lower.MQh6.S173
import TSPShards.Lower.MQh6.S174
import TSPShards.Lower.MQh6.S175
import TSPShards.Lower.MQh6.S176
import TSPShards.Lower.MQh6.S177
import TSPShards.Lower.MQh6.S178
import TSPShards.Lower.MQh6.S179
import TSPShards.Lower.MQh6.S180
import TSPShards.Lower.MQh6.S181
import TSPShards.Lower.MQh6.S182
import TSPShards.Lower.MQh6.S183
import TSPShards.Lower.MQh6.S184
import TSPShards.Lower.MQh6.S185
import TSPShards.Lower.MQh6.S186
import TSPShards.Lower.MQh6.S187
import TSPShards.Lower.MQh6.S188
import TSPShards.Lower.MQh6.S189
import TSPShards.Lower.MQh6.S190
import TSPShards.Lower.MQh6.S191
import TSPShards.Lower.MQh6.S192
import TSPShards.Lower.MQh6.S193
import TSPShards.Lower.MQh6.S194
import TSPShards.Lower.MQh6.S195
import TSPShards.Lower.MQh6.S196
import TSPShards.Lower.MQh6.S197
import TSPShards.Lower.MQh6.S198
import TSPShards.Lower.MQh6.S199
import TSPShards.Lower.MQh6.S200
import TSPShards.Lower.MQh6.S201
import TSPShards.Lower.MQh6.S202
import TSPShards.Lower.MQh6.S203
import TSPShards.Lower.MQh6.S204
import TSPShards.Lower.MQh6.S205
import TSPShards.Lower.MQh6.S206
import TSPShards.Lower.MQh6.S207
import TSPShards.Lower.MQh6.S208
import TSPShards.Lower.MQh6.S209
import TSPShards.Lower.MQh6.S210
import TSPShards.Lower.MQh6.S211
import TSPShards.Lower.MQh6.S212
import TSPShards.Lower.MQh6.S213
import TSPShards.Lower.MQh6.S214
import TSPShards.Lower.MQh6.S215
import TSPShards.Lower.MQh6.S216
import TSPShards.Lower.MQh6.S217
import TSPShards.Lower.MQh6.S218
import TSPShards.Lower.MQh6.S219
import TSPShards.Lower.MQh6.S220
import TSPShards.Lower.MQh6.S221
import TSPShards.Lower.MQh6.S222
import TSPShards.Lower.MQh6.S223
import TSPShards.Lower.MQh6.S224
import TSPShards.Lower.MQh6.S225
import TSPShards.Lower.MQh6.S226
import TSPShards.Lower.MQh6.S227
import TSPShards.Lower.MQh6.S228
import TSPShards.Lower.MQh6.S229
import TSPShards.Lower.MQh6.S230
import TSPShards.Lower.MQh6.S231
import TSPShards.Lower.MQh6.S232
import TSPShards.Lower.MQh6.S233
import TSPShards.Lower.MQh6.S234
import TSPShards.Lower.MQh6.S235
import TSPShards.Lower.MQh6.S236
import TSPShards.Lower.MQh6.S237
import TSPShards.Lower.MQh6.S238
import TSPShards.Lower.MQh6.S239
import TSPShards.Lower.MQh6.S240
import TSPShards.Lower.MQh6.S241
import TSPShards.Lower.MQh6.S242
import TSPShards.Lower.MQh6.S243
import TSPShards.Lower.MQh6.S244
import TSPShards.Lower.MQh6.S245
import TSPShards.Lower.MQh6.S246
import TSPShards.Lower.MQh6.S247
import TSPShards.Lower.MQh6.S248
import TSPShards.Lower.MQh6.S249
import TSPShards.Lower.MQh6.S250
import TSPShards.Lower.MQh6.S251
import TSPShards.Lower.MQh6.S252
import TSPShards.Lower.MQh6.S253
import TSPShards.Lower.MQh6.S254
import TSPShards.Lower.MQh6.S255
import TSPShards.Lower.MQh6.S256
import TSPShards.Lower.MQh6.S257
import TSPShards.Lower.MQh6.S258
import TSPShards.Lower.MQh6.S259
import TSPShards.Lower.MQh6.S260
import TSPShards.Lower.MQh6.S261
import TSPShards.Lower.MQh6.S262
import TSPShards.Lower.MQh6.S263
import TSPShards.Lower.MQh6.S264
import TSPShards.Lower.MQh6.S265
import TSPShards.Lower.MQh6.S266
import TSPShards.Lower.MQh6.S267
import TSPShards.Lower.MQh6.S268
import TSPShards.Lower.MQh6.S269
import TSPShards.Lower.MQh6.S270
import TSPShards.Lower.MQh6.S271
import TSPShards.Lower.MQh6.S272
import TSPShards.Lower.MQh6.S273
import TSPShards.Lower.MQh6.S274
import TSPShards.Lower.MQh6.S275
import TSPShards.Lower.MQh6.S276
import TSPShards.Lower.MQh6.S277
import TSPShards.Lower.MQh6.S278
import TSPShards.Lower.MQh6.S279
import TSPShards.Lower.MQh6.S280
import TSPShards.Lower.MQh6.S281
import TSPShards.Lower.MQh6.S282
import TSPShards.Lower.MQh6.S283
import TSPShards.Lower.MQh6.S284
import TSPShards.Lower.MQh6.S285
import TSPShards.Lower.MQh6.S286
import TSPShards.Lower.MQh6.S287
import TSPShards.Lower.MQh6.S288
import TSPShards.Lower.MQh6.S289
import TSPShards.Lower.MQh6.S290
import TSPShards.Lower.MQh6.S291
import TSPShards.Lower.MQh6.S292
import TSPShards.Lower.MQh6.S293
import TSPShards.Lower.MQh6.S294
import TSPShards.Lower.MQh6.S295
import TSPShards.Lower.MQh6.S296
import TSPShards.Lower.MQh6.S297
import TSPShards.Lower.MQh6.S298
import TSPShards.Lower.MQh6.S299
import TSPShards.Lower.MQh6.S300
import TSPShards.Lower.MQh6.S301
import TSPShards.Lower.MQh6.S302
import TSPShards.Lower.MQh6.S303
import TSPShards.Lower.MQh6.S304
import TSPShards.Lower.MQh6.S305
import TSPShards.Lower.MQh6.S306
import TSPShards.Lower.MQh6.S307
import TSPShards.Lower.MQh6.S308
import TSPShards.Lower.MQh6.S309
import TSPShards.Lower.MQh6.S310
import TSPShards.Lower.MQh6.S311
import TSPShards.Lower.MQh6.S312
import TSPShards.Lower.MQh6.S313
import TSPShards.Lower.MQh6.S314
import TSPShards.Lower.MQh6.S315
import TSPShards.Lower.MQh6.S316
import TSPShards.Lower.MQh6.S317
import TSPShards.Lower.MQh6.S318
import TSPShards.Lower.MQh6.S319
import TSPShards.Lower.MQh6.S320
import TSPShards.Lower.MQh6.S321
import TSPShards.Lower.MQh6.S322
import TSPShards.Lower.MQh6.S323
import TSPShards.Lower.MQh6.S324
import TSPShards.Lower.MQh6.S325
import TSPShards.Lower.MQh6.S326
import TSPShards.Lower.MQh6.S327
import TSPShards.Lower.MQh6.S328
import TSPShards.Lower.MQh6.S329
import TSPShards.Lower.MQh6.S330
import TSPShards.Lower.MQh6.S331
import TSPShards.Lower.MQh6.S332
import TSPShards.Lower.MQh6.S333
import TSPShards.Lower.MQh6.S334
import TSPShards.Lower.MQh6.S335
import TSPShards.Lower.MQh6.S336
import TSPShards.Lower.MQh6.S337
import TSPShards.Lower.MQh6.S338
import TSPShards.Lower.MQh6.S339
import TSPShards.Lower.MQh6.S340
import TSPShards.Lower.MQh6.S341
import TSPShards.Lower.MQh6.S342
import TSPShards.Lower.MQh6.S343
import TSPShards.Lower.MQh6.S344
import TSPShards.Lower.MQh6.S345
import TSPShards.Lower.MQh6.S346
import TSPShards.Lower.MQh6.S347
import TSPShards.Lower.MQh6.S348
import TSPShards.Lower.MQh6.S349
import TSPShards.Lower.MQh6.S350
import TSPShards.Lower.MQh6.S351
import TSPShards.Lower.MQh6.S352
import TSPShards.Lower.MQh6.S353
import TSPShards.Lower.MQh6.S354
import TSPShards.Lower.MQh6.S355
import TSPShards.Lower.MQh6.S356
import TSPShards.Lower.MQh6.S357
import TSPShards.Lower.MQh6.S358
import TSPShards.Lower.MQh6.S359
import TSPShards.Lower.MQh6.S360
import TSPShards.Lower.MQh6.S361
import TSPShards.Lower.MQh6.S362
import TSPShards.Lower.MQh6.S363
import TSPShards.Lower.MQh6.S364
import TSPShards.Lower.MQh6.S365
import TSPShards.Lower.MQh6.S366
import TSPShards.Lower.MQh6.S367
import TSPShards.Lower.MQh6.S368
import TSPShards.Lower.MQh6.S369
import TSPShards.Lower.MQh6.S370
import TSPShards.Lower.MQh6.S371
import TSPShards.Lower.MQh6.S372
import TSPShards.Lower.MQh6.S373
import TSPShards.Lower.MQh6.S374
import TSPShards.Lower.MQh6.S375
import TSPShards.Lower.MQh6.S376
import TSPShards.Lower.MQh6.S377
import TSPShards.Lower.MQh6.S378
import TSPShards.Lower.MQh6.S379
import TSPShards.Lower.MQh6.S380
import TSPShards.Lower.MQh6.S381
import TSPShards.Lower.MQh6.S382
import TSPShards.Lower.MQh6.S383
import TSPShards.Lower.MQh6.S384
import TSPShards.Lower.MQh6.S385
import TSPShards.Lower.MQh6.S386
import TSPShards.Lower.MQh6.S387
import TSPShards.Lower.MQh6.S388
import TSPShards.Lower.MQh6.S389
import TSPShards.Lower.MQh6.S390
import TSPShards.Lower.MQh6.S391
import TSPShards.Lower.MQh6.S392
import TSPShards.Lower.MQh6.S393
import TSPShards.Lower.MQh6.S394
import TSPShards.Lower.MQh6.S395
import TSPShards.Lower.MQh6.S396
import TSPShards.Lower.MQh6.S397
import TSPShards.Lower.MQh6.S398
import TSPShards.Lower.MQh6.S399
import TSPShards.Lower.MQh6.S400
import TSPShards.Lower.MQh6.S401
import TSPShards.Lower.MQh6.S402
import TSPShards.Lower.MQh6.S403
import TSPShards.Lower.MQh6.S404
import TSPShards.Lower.MQh6.S405
import TSPShards.Lower.MQh6.S406
import TSPShards.Lower.MQh6.S407
import TSPShards.Lower.MQh6.S408
import TSPShards.Lower.MQh6.S409
import TSPShards.Lower.MQh6.S410
import TSPShards.Lower.MQh6.S411
import TSPShards.Lower.MQh6.S412
import TSPShards.Lower.MQh6.S413
import TSPShards.Lower.MQh6.S414
import TSPShards.Lower.MQh6.S415
import TSPShards.Lower.MQh6.S416
import TSPShards.Lower.MQh6.S417
import TSPShards.Lower.MQh6.S418
import TSPShards.Lower.MQh6.S419
import TSPShards.Lower.MQh6.S420
import TSPShards.Lower.MQh6.S421
import TSPShards.Lower.MQh6.S422
import TSPShards.Lower.MQh6.S423
import TSPShards.Lower.MQh6.S424
import TSPShards.Lower.MQh6.S425
import TSPShards.Lower.MQh6.S426
import TSPShards.Lower.MQh6.S427
import TSPShards.Lower.MQh6.S428
import TSPShards.Lower.MQh6.S429
import TSPShards.Lower.MQh6.S430
import TSPShards.Lower.MQh6.S431
import TSPShards.Lower.MQh6.S432
import TSPShards.Lower.MQh6.S433
import TSPShards.Lower.MQh6.S434
import TSPShards.Lower.MQh6.S435
import TSPShards.Lower.MQh6.S436
import TSPShards.Lower.MQh6.S437
import TSPShards.Lower.MQh6.S438
import TSPShards.Lower.MQh6.S439
import TSPShards.Lower.MQh6.S440
import TSPShards.Lower.MQh6.S441
import TSPShards.Lower.MQh6.S442
import TSPShards.Lower.MQh6.S443
import TSPShards.Lower.MQh6.S444
import TSPShards.Lower.MQh6.S445
import TSPShards.Lower.MQh6.S446
import TSPShards.Lower.MQh6.S447
import TSPShards.Lower.MQh6.S448
import TSPShards.Lower.MQh6.S449
import TSPShards.Lower.MQh6.S450
import TSPShards.Lower.MQh6.S451
import TSPShards.Lower.MQh6.S452
import TSPShards.Lower.MQh6.S453
import TSPShards.Lower.MQh6.S454
import TSPShards.Lower.MQh6.S455
import TSPShards.Lower.MQh6.S456
import TSPShards.Lower.MQh6.S457
import TSPShards.Lower.MQh6.S458
import TSPShards.Lower.MQh6.S459
import TSPShards.Lower.MQh6.S460
import TSPShards.Lower.MQh6.S461
import TSPShards.Lower.MQh6.S462
import TSPShards.Lower.MQh6.S463
import TSPShards.Lower.MQh6.S464
import TSPShards.Lower.MQh6.S465
import TSPShards.Lower.MQh6.S466
import TSPShards.Lower.MQh6.S467
import TSPShards.Lower.MQh6.S468
import TSPShards.Lower.MQh6.S469
import TSPShards.Lower.MQh6.S470
import TSPShards.Lower.MQh6.S471
import TSPShards.Lower.MQh6.S472
import TSPShards.Lower.MQh6.S473
import TSPShards.Lower.MQh6.S474
import TSPShards.Lower.MQh6.S475
import TSPShards.Lower.MQh6.S476
import TSPShards.Lower.MQh6.S477
import TSPShards.Lower.MQh6.S478
import TSPShards.Lower.MQh6.S479
import TSPShards.Lower.MQh6.S480
import TSPShards.Lower.MQh6.S481
import TSPShards.Lower.MQh6.S482
import TSPShards.Lower.MQh6.S483
import TSPShards.Lower.MQh6.S484
import TSPShards.Lower.MQh6.S485
import TSPShards.Lower.MQh6.S486
import TSPShards.Lower.MQh6.S487
import TSPShards.Lower.MQh6.S488
import TSPShards.Lower.MQh6.S489
import TSPShards.Lower.MQh6.S490
import TSPShards.Lower.MQh6.S491
import TSPShards.Lower.MQh6.S492
import TSPShards.Lower.MQh6.S493
import TSPShards.Lower.MQh6.S494
import TSPShards.Lower.MQh6.S495
import TSPShards.Lower.MQh6.S496
import TSPShards.Lower.MQh6.S497
import TSPShards.Lower.MQh6.S498
import TSPShards.Lower.MQh6.S499
import TSPShards.Lower.MQh6.S500
import TSPShards.Lower.MQh6.S501
import TSPShards.Lower.MQh6.S502
import TSPShards.Lower.MQh6.S503
import TSPShards.Lower.MQh6.S504
import TSPShards.Lower.MQh6.S505
import TSPShards.Lower.MQh6.S506
import TSPShards.Lower.MQh6.S507
import TSPShards.Lower.MQh6.S508
import TSPShards.Lower.MQh6.S509
import TSPShards.Lower.MQh6.S510
import TSPShards.Lower.MQh6.S511
import TSPShards.Lower.MQh6.S512
import TSPShards.Lower.MQh6.S513
import TSPShards.Lower.MQh6.S514
import TSPShards.Lower.MQh6.S515
import TSPShards.Lower.MQh6.S516
import TSPShards.Lower.MQh6.S517
import TSPShards.Lower.MQh6.S518
import TSPShards.Lower.MQh6.S519
import TSPShards.Lower.MQh6.S520
import TSPShards.Lower.MQh6.S521
import TSPShards.Lower.MQh6.S522
import TSPShards.Lower.MQh6.S523
import TSPShards.Lower.MQh6.S524
import TSPShards.Lower.MQh6.S525
import TSPShards.Lower.MQh6.S526
import TSPShards.Lower.MQh6.S527
import TSPShards.Lower.MQh6.S528
import TSPShards.Lower.MQh6.S529
import TSPShards.Lower.MQh6.S530
import TSPShards.Lower.MQh6.S531
import TSPShards.Lower.MQh6.S532
import TSPShards.Lower.MQh6.S533
import TSPShards.Lower.MQh6.S534
import TSPShards.Lower.MQh6.S535
import TSPShards.Lower.MQh6.S536
import TSPShards.Lower.MQh6.S537
import TSPShards.Lower.MQh6.S538
import TSPShards.Lower.MQh6.S539
import TSPShards.Lower.MQh6.S540
import TSPShards.Lower.MQh6.S541
import TSPShards.Lower.MQh6.S542
import TSPShards.Lower.MQh6.S543
import TSPShards.Lower.MQh6.S544
import TSPShards.Lower.MQh6.S545
import TSPShards.Lower.MQh6.S546
import TSPShards.Lower.MQh6.S547
import TSPShards.Lower.MQh6.S548
import TSPShards.Lower.MQh6.S549
import TSPShards.Lower.MQh6.S550
import TSPShards.Lower.MQh6.S551
import TSPShards.Lower.MQh6.S552
import TSPShards.Lower.MQh6.S553
import TSPShards.Lower.MQh6.S554
import TSPShards.Lower.MQh6.S555
import TSPShards.Lower.MQh6.S556
import TSPShards.Lower.MQh6.S557
import TSPShards.Lower.MQh6.S558
import TSPShards.Lower.MQh6.S559
import TSPShards.Lower.MQh6.S560
import TSPShards.Lower.MQh6.S561
import TSPShards.Lower.MQh6.S562
import TSPShards.Lower.MQh6.S563
import TSPShards.Lower.MQh6.S564
import TSPShards.Lower.MQh6.S565
import TSPShards.Lower.MQh6.S566
import TSPShards.Lower.MQh6.S567
import TSPShards.Lower.MQh6.S568
import TSPShards.Lower.MQh6.S569
import TSPShards.Lower.MQh6.S570
import TSPShards.Lower.MQh6.S571
import TSPShards.Lower.MQh6.S572
import TSPShards.Lower.MQh6.S573
import TSPShards.Lower.MQh6.S574
import TSPShards.Lower.MQh6.S575
import TSPShards.Lower.MQh6.S576
import TSPShards.Lower.MQh6.S577
import TSPShards.Lower.MQh6.S578
import TSPShards.Lower.MQh6.S579
import TSPShards.Lower.MQh6.S580
import TSPShards.Lower.MQh6.S581
import TSPShards.Lower.MQh6.S582
import TSPShards.Lower.MQh6.S583
import TSPShards.Lower.MQh6.S584
import TSPShards.Lower.MQh6.S585
import TSPShards.Lower.MQh6.S586
import TSPShards.Lower.MQh6.S587
import TSPShards.Lower.MQh6.S588
import TSPShards.Lower.MQh6.S589
import TSPShards.Lower.MQh6.S590
import TSPShards.Lower.MQh6.S591
import TSPShards.Lower.MQh6.S592
import TSPShards.Lower.MQh6.S593
import TSPShards.Lower.MQh6.S594
import TSPShards.Lower.MQh6.S595
import TSPShards.Lower.MQh6.S596
import TSPShards.Lower.MQh6.S597
import TSPShards.Lower.MQh6.S598
import TSPShards.Lower.MQh6.S599
import TSPShards.Lower.MQh6.S600
import TSPShards.Lower.MQh6.S601
import TSPShards.Lower.MQh6.S602
import TSPShards.Lower.MQh6.S603
import TSPShards.Lower.MQh6.S604
import TSPShards.Lower.MQh6.S605
import TSPShards.Lower.MQh6.S606
import TSPShards.Lower.MQh6.S607
import TSPShards.Lower.MQh6.S608
import TSPShards.Lower.MQh6.S609
import TSPShards.Lower.MQh6.S610
import TSPShards.Lower.MQh6.S611
import TSPShards.Lower.MQh6.S612
import TSPShards.Lower.MQh6.S613
import TSPShards.Lower.MQh6.S614
import TSPShards.Lower.MQh6.S615
import TSPShards.Lower.MQh6.S616
import TSPShards.Lower.MQh6.S617
import TSPShards.Lower.MQh6.S618
import TSPShards.Lower.MQh6.S619
import TSPShards.Lower.MQh6.S620
import TSPShards.Lower.MQh6.S621
import TSPShards.Lower.MQh6.S622
import TSPShards.Lower.MQh6.S623
import TSPShards.Lower.MQh6.S624
import TSPShards.Lower.MQh6.S625
import TSPShards.Lower.MQh6.S626
import TSPShards.Lower.MQh6.S627
import TSPShards.Lower.MQh6.S628
import TSPShards.Lower.MQh6.S629
import TSPShards.Lower.MQh6.S630
import TSPShards.Lower.MQh6.S631
import TSPShards.Lower.MQh6.S632
import TSPShards.Lower.MQh6.S633
import TSPShards.Lower.MQh6.S634
import TSPShards.Lower.MQh6.S635
import TSPShards.Lower.MQh6.S636
import TSPShards.Lower.MQh6.S637
import TSPShards.Lower.MQh6.S638
import TSPShards.Lower.MQh6.S639
import TSPShards.Lower.MQh6.S640
import TSPShards.Lower.MQh6.S641
import TSPShards.Lower.MQh6.S642
import TSPShards.Lower.MQh6.S643
import TSPShards.Lower.MQh6.S644
import TSPShards.Lower.MQh6.S645
import TSPShards.Lower.MQh6.S646
import TSPShards.Lower.MQh6.S647
import TSPShards.Lower.MQh6.S648
import TSPShards.Lower.MQh6.S649
import TSPShards.Lower.MQh6.S650
import TSPShards.Lower.MQh6.S651
import TSPShards.Lower.MQh6.S652
import TSPShards.Lower.MQh6.S653
import TSPShards.Lower.MQh6.S654
import TSPShards.Lower.MQh6.S655
import TSPShards.Lower.MQh6.S656
import TSPShards.Lower.MQh6.S657
import TSPShards.Lower.MQh6.S658
import TSPShards.Lower.MQh6.S659
import TSPShards.Lower.MQh6.S660
import TSPShards.Lower.MQh6.S661
import TSPShards.Lower.MQh6.S662
import TSPShards.Lower.MQh6.S663
import TSPShards.Lower.MQh6.S664
import TSPShards.Lower.MQh6.S665
import TSPShards.Lower.MQh6.S666
import TSPShards.Lower.MQh6.S667
import TSPShards.Lower.MQh6.S668
import TSPShards.Lower.MQh6.S669
import TSPShards.Lower.MQh6.S670
import TSPShards.Lower.MQh6.S671
import TSPShards.Lower.MQh6.S672
import TSPShards.Lower.MQh6.S673
import TSPShards.Lower.MQh6.S674
import TSPShards.Lower.MQh6.S675
import TSPShards.Lower.MQh6.S676
import TSPShards.Lower.MQh6.S677
import TSPShards.Lower.MQh6.S678
import TSPShards.Lower.MQh6.S679
import TSPShards.Lower.MQh6.S680
import TSPShards.Lower.MQh6.S681
import TSPShards.Lower.MQh6.S682
import TSPShards.Lower.MQh6.S683
import TSPShards.Lower.MQh6.S684
import TSPShards.Lower.MQh6.S685
import TSPShards.Lower.MQh6.S686
import TSPShards.Lower.MQh6.S687
import TSPShards.Lower.MQh6.S688
import TSPShards.Lower.MQh6.S689
import TSPShards.Lower.MQh6.S690
import TSPShards.Lower.MQh6.S691
import TSPShards.Lower.MQh6.S692
import TSPShards.Lower.MQh6.S693
import TSPShards.Lower.MQh6.S694
import TSPShards.Lower.MQh6.S695
import TSPShards.Lower.MQh6.S696
import TSPShards.Lower.MQh6.S697
import TSPShards.Lower.MQh6.S698
import TSPShards.Lower.MQh6.S699
import TSPShards.Lower.MQh6.S700
import TSPShards.Lower.MQh6.S701
import TSPShards.Lower.MQh6.S702
import TSPShards.Lower.MQh6.S703
import TSPShards.Lower.MQh6.S704
import TSPShards.Lower.MQh6.S705
import TSPShards.Lower.MQh6.S706
import TSPShards.Lower.MQh6.S707
import TSPShards.Lower.MQh6.S708
import TSPShards.Lower.MQh6.S709
import TSPShards.Lower.MQh6.S710
import TSPShards.Lower.MQh6.S711
import TSPShards.Lower.MQh6.S712
import TSPShards.Lower.MQh6.S713
import TSPShards.Lower.MQh6.S714
import TSPShards.Lower.MQh6.S715
import TSPShards.Lower.MQh6.S716
import TSPShards.Lower.MQh6.S717
import TSPShards.Lower.MQh6.S718
import TSPShards.Lower.MQh6.S719
import TSPShards.Lower.MQh6.S720
import TSPShards.Lower.MQh6.S721
import TSPShards.Lower.MQh6.S722
import TSPShards.Lower.MQh6.S723
import TSPShards.Lower.MQh6.S724
import TSPShards.Lower.MQh6.S725
import TSPShards.Lower.MQh6.S726
import TSPShards.Lower.MQh6.S727
import TSPShards.Lower.MQh6.S728
import TSPShards.Lower.MQh6.S729
import TSPShards.Lower.MQh6.S730
import TSPShards.Lower.MQh6.S731
import TSPShards.Lower.MQh6.S732
import TSPShards.Lower.MQh6.S733
import TSPShards.Lower.MQh6.S734
import TSPShards.Lower.MQh6.S735
import TSPShards.Lower.MQh6.S736
import TSPShards.Lower.MQh6.S737
import TSPShards.Lower.MQh6.S738
import TSPShards.Lower.MQh6.S739
import TSPShards.Lower.MQh6.S740
import TSPShards.Lower.MQh6.S741
import TSPShards.Lower.MQh6.S742
import TSPShards.Lower.MQh6.S743
import TSPShards.Lower.MQh6.S744
import TSPShards.Lower.MQh6.S745
import TSPShards.Lower.MQh6.S746
import TSPShards.Lower.MQh6.S747
import TSPShards.Lower.MQh6.S748
import TSPShards.Lower.MQh6.S749
import TSPShards.Lower.MQh6.S750
import TSPShards.Lower.MQh6.S751
import TSPShards.Lower.MQh6.S752
import TSPShards.Lower.MQh6.S753
import TSPShards.Lower.MQh6.S754
import TSPShards.Lower.MQh6.S755
import TSPShards.Lower.MQh6.S756
import TSPShards.Lower.MQh6.S757
import TSPShards.Lower.MQh6.S758
import TSPShards.Lower.MQh6.S759
import TSPShards.Lower.MQh6.S760
import TSPShards.Lower.MQh6.S761
import TSPShards.Lower.MQh6.S762
import TSPShards.Lower.MQh6.S763
import TSPShards.Lower.MQh6.S764
import TSPShards.Lower.MQh6.S765
import TSPShards.Lower.MQh6.S766
import TSPShards.Lower.MQh6.S767
import TSPShards.Lower.MQh6.S768
import TSPShards.Lower.MQh6.S769
import TSPShards.Lower.MQh6.S770
import TSPShards.Lower.MQh6.S771
import TSPShards.Lower.MQh6.S772
import TSPShards.Lower.MQh6.S773
import TSPShards.Lower.MQh6.S774
import TSPShards.Lower.MQh6.S775
import TSPShards.Lower.MQh6.S776
import TSPShards.Lower.MQh6.S777
import TSPShards.Lower.MQh6.S778
import TSPShards.Lower.MQh6.S779
import TSPShards.Lower.MQh6.S780
import TSPShards.Lower.MQh6.S781
import TSPShards.Lower.MQh6.S782
import TSPShards.Lower.MQh6.S783
import TSPShards.Lower.MQh6.S784
import TSPShards.Lower.MQh6.S785
import TSPShards.Lower.MQh6.S786
import TSPShards.Lower.MQh6.S787
import TSPShards.Lower.MQh6.S788
import TSPShards.Lower.MQh6.S789
import TSPShards.Lower.MQh6.S790
import TSPShards.Lower.MQh6.S791
import TSPShards.Lower.MQh6.S792
import TSPShards.Lower.MQh6.S793
import TSPShards.Lower.MQh6.S794
import TSPShards.Lower.MQh6.S795
import TSPShards.Lower.MQh6.S796
import TSPShards.Lower.MQh6.S797
import TSPShards.Lower.MQh6.S798
import TSPShards.Lower.MQh6.S799
import TSPShards.Lower.MQh6.S800
import TSPShards.Lower.MQh6.S801
import TSPShards.Lower.MQh6.S802
import TSPShards.Lower.MQh6.S803
import TSPShards.Lower.MQh6.S804
import TSPShards.Lower.MQh6.S805
import TSPShards.Lower.MQh6.S806
import TSPShards.Lower.MQh6.S807
import TSPShards.Lower.MQh6.S808
import TSPShards.Lower.MQh6.S809
import TSPShards.Lower.MQh6.S810
import TSPShards.Lower.MQh6.S811
import TSPShards.Lower.MQh6.S812
import TSPShards.Lower.MQh6.S813
import TSPShards.Lower.MQh6.S814
import TSPShards.Lower.MQh6.S815
import TSPShards.Lower.MQh6.S816
import TSPShards.Lower.MQh6.S817
import TSPShards.Lower.MQh6.S818
import TSPShards.Lower.MQh6.S819
import TSPShards.Lower.MQh6.S820
import TSPShards.Lower.MQh6.S821
import TSPShards.Lower.MQh6.S822
import TSPShards.Lower.MQh6.S823
import TSPShards.Lower.MQh6.S824
import TSPShards.Lower.MQh6.S825
import TSPShards.Lower.MQh6.S826
import TSPShards.Lower.MQh6.S827
import TSPShards.Lower.MQh6.S828
import TSPShards.Lower.MQh6.S829
import TSPShards.Lower.MQh6.S830
import TSPShards.Lower.MQh6.S831
import TSPShards.Lower.MQh6.S832
import TSPShards.Lower.MQh6.S833
import TSPShards.Lower.MQh6.S834
import TSPShards.Lower.MQh6.S835
import TSPShards.Lower.MQh6.S836
import TSPShards.Lower.MQh6.S837
import TSPShards.Lower.MQh6.S838
import TSPShards.Lower.Wn200.S00
import TSPShards.Lower.Wn200.S01
import TSPShards.Lower.Wn200.S02
import TSPShards.Lower.Wn200.S03
import TSPShards.Lower.Wn200.S04
import TSPShards.Lower.Wn200.S05
import TSPShards.Lower.Wn200.S06
import TSPShards.Lower.Wn200.S07
import TSPShards.Lower.Wn200.S08
import TSPShards.Lower.Wn200.S09
import TSPShards.Lower.Wn200.S10
import TSPShards.Lower.Wn200.S11
import TSPShards.Lower.Wn200.S12
import TSPShards.Lower.Wn200.S13
import TSPShards.Lower.Wn200.S14
import TSPShards.Lower.Wn200.S15
import TSPShards.Lower.Wn200.S16
import TSPShards.Lower.Wn200.S17
import TSPShards.Lower.Wn200.S18
import TSPShards.Lower.Wn200.S19
import TSPShards.Lower.Wn200.S20
import TSPShards.Lower.Wn200.S21
import TSPShards.Lower.Wn200.S22
import TSPShards.Lower.Wn200.S23
import TSPShards.Lower.Wn200.S24
import TSPShards.Lower.Wn200.S25
import TSPShards.Lower.Wn200.S26
import TSPShards.Lower.Wn200.S27
import TSPShards.Lower.Wn200.S28
import TSPShards.Lower.Wn200.S29
import TSPShards.Lower.Wn200.S30
import TSPShards.Lower.Wn200.S31
import TSPShards.Lower.Wn200.S32
import TSPShards.Lower.Wn200.S33
import TSPShards.Lower.Wn200.S34
import TSPShards.Lower.Wn200.S35
import TSPShards.Lower.Wn200.S36
import TSPShards.Lower.Wn200.S37
import TSPShards.Lower.Wn200.S38
import TSPShards.Lower.Wn200.S39
import TSPShards.Lower.Wn200.S40
import TSPShards.Lower.Wn200.S41
import TSPShards.Lower.Wn200.S42
import TSPShards.Lower.Wn200.S43
import TSPShards.Lower.Wn200.S44
import TSPShards.Lower.Wn200.S45
import TSPShards.Lower.Wn200.S46
import TSPShards.Lower.Wn200.S47
import TSPShards.Lower.Wn200.S48
import TSPShards.Lower.Wn200.S49
import TSPShards.Lower.Wn200.S50
import TSPShards.Lower.Wn200.S51
import TSPShards.Lower.Wn200.S52
import TSPShards.Lower.Wn200.S53
import TSPShards.Lower.Wn200.S54
import TSPShards.Lower.Wn200.S55
import TSPShards.Lower.Wn200.S56
import TSPShards.Lower.Wn200.S57
import TSPShards.Lower.Wn200.S58
import TSPShards.Lower.Wn200.S59
import TSPShards.Lower.Wn200.S60
import TSPShards.Lower.Wn200.S61
import TSPShards.Lower.Wn200.S62
import TSPShards.Lower.Wn200.S63
import TSPShards.Lower.Wn200.S64
import TSPShards.Lower.Wn200.S65
import TSPShards.Lower.Wn200.S66
import TSPShards.Lower.Wn200.S67
import TSPShards.Lower.Wn200.S68
import TSPShards.Lower.Wn200.S69
import TSPShards.Lower.Wn200.S70
import TSPShards.Lower.Wn200.S71
import TSPShards.Lower.Wn200.S72
import TSPShards.Lower.Wn200.S73
import TSPShards.Lower.Wn200.S74
import TSPShards.Lower.Wn200.S75
-- END gen_shards m06656 imports

/-!
# The checked lower bounds of the large instances

Frozen shapes (BLUEPRINT.md Section 5.8), owned by WP-N10. Each milestone has an eventual form
`expectedTourLength_ge_<c>`, `c - ε ≤ E L_n/√n` for all large `n` (REVIEW_1.md finding 2), and an
L form for every BHH constant, which follows from the eventual form by
`BHHBounds.le_of_eventually_expectedTourLength`. The constants are planning values (FEASIBILITY.md
Section 1) that the integrator fixes when the checks of the milestone have passed on small grids.
The proofs of the eventual forms combine the shard theorems of `TSPShards`, which this module
imports once they exist, with the soundness theorems of `TSPConstant/Cert`, for example
`TSPConstant.eventually_lower_of_checks`.

State (WP-N10, 29 Nov): the shards of the instance 0.652 (J 3,072 × 2,048 and grid T-b,
`⟨1/200, 101/100, 11/2, 11/2, 6, 6, 1/50⟩`) are generated in `TSPShards/Lower/J3072/` and
`TSPShards/Lower/Tb/` by `scripts/gen_shards.py` from the bounds that the checker computed, but
not built, because their `native_decide` runs take hours (`lean_work/wp/WP-N10.md`). The
blocks between the markers `gen_shards m0652` stay empty and `expectedTourLength_ge_0652` keeps
its `sorry` until the orchestrator has built the shards; then `python3 -I scripts/gen_shards.py
install m0652` writes the imports of the shards, the cuts and bounds, the combination by
`TSPConstant.eventually_lower_of_checks` and the proof, and replaces the audit lines of
`TSPMain/Audit.lean`.

State (WP-N10c, 3 Dec): `expectedTourLength_ge_0663` is proved from the shards of the instance
`m0663` (generated in `TSPShards/Lower/<term>/` by `scripts/gen_shards.py`, not built) with
`TSPConstant.WP_N10c.eventually_lower_B5_of_bounds`, and `expectedTourLength_ge_0655`, `_0660` and
`_06615` follow from it by `TSPConstant.WP_N10c.eventually_lower_mono`. The blocks between the
markers `gen_shards m0663` hold the shard imports, the cuts and bounds of the seven terms and the
combination (`lean_work/wp/WP-N10c.md`).

State (WP-N10d, 6 Dec): `expectedTourLength_ge_06656` is proved from the 2,474 shards of the
instance `m06656` at the paper's grids (`TSPShards/Lower/{JF393216, TFf, T2Rh10, T3Bh9, Ah8, MQh6,
Wn200}/`, `B = 0.6656251816`) with `TSPConstant.WP_N10c.eventually_lower_B5_of_bounds`; the blocks
between the markers `gen_shards m06656` were written by `python3 -I scripts/gen_shards.py install
m06656` (`lean_work/wp/WP-N10d.md`). The T2 and T3 shards use the checks
`TSPCheck.T2Ring.rangeFloat` and `TSPCheck.T3B.blockFloat` of WP-N12a and WP-N12b.
-/

-- BEGIN gen_shards m0652 data
namespace TSPConstant.WP_N10

open TSPCheck DirArithModel

/-- Row cuts of the J shards of `m0652` (Proposition 5.3 on the grid `3072 × 2048`). -/
def m0652CutJ (k : ℕ) : ℕ :=
  List.getD
    [0, 768, 1536, 2304, 3072] k 3072

/-- Bounds of the J shards of `m0652`, numerators over `2^64`. -/
def m0652BJ (k : ℕ) : Fix 64 :=
  ⟨List.getD
    [10936621165665086195, 9015295661266987, 46986, 1536] k 0⟩

/-- Level cuts of the T shards of `m0652` (Proposition 6.7 on the grid T-b). -/
def m0652CutT (k : ℕ) : ℕ :=
  List.getD
    [0, 19, 32, 44, 54, 62, 68, 73, 79, 85, 91, 97, 102, 108, 114, 119, 125, 131, 137, 143, 149,
     155, 161, 167, 173, 179, 185, 190, 195, 201, 207, 213, 218, 224, 230, 235, 241, 247, 252] k 252

/-- Bounds of the T shards of `m0652`, numerators over `2^64`. -/
def m0652BT (k : ℕ) : Fix 64 :=
  ⟨List.getD
    [2776494938762898, 37161202603078424, 49786661637622612, 40251386754392616, 29123527764775952,
     19626661574802661, 14820388799076985, 15919950945313779, 13940748946325317, 12147091252968031,
     10540751295165335, 7684193741627038, 8043786742853456, 6903259075931647, 4982658975582097,
     5165826815743127, 4387920467741078, 3714304961811224, 3133567895918029, 2635039070156567,
     2208848129894659, 1845953034716210, 1538144167588475, 1278029941046301, 1059006699655587,
     875217688856278, 610791805267217, 519109872161007, 520157489272375, 426147360924822,
     348380508057529, 240800598621342, 239524411606990, 194731065168912, 133942809688294,
     132621260516538, 107302224503003, 59826182052013] k 0⟩

/-- The row cuts of `m0652` are monotone. -/
theorem m0652CutJ_mono : Monotone m0652CutJ :=
  monotone_getD _ _ (by decide) (by decide)

/-- The level cuts of `m0652` are monotone. -/
theorem m0652CutT_mono : Monotone m0652CutT :=
  monotone_getD _ _ (by decide) (by decide)

/-- The 4 J shards of `m0652` pass. -/
theorem m0652_hJ : ∀ k < 4, TSPCheck.J.rows kappa0Fix64 c0Fix64 ⟨3072, 2048⟩
    (m0652CutJ k) (m0652CutJ (k + 1)) (m0652BJ k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.J3072.s0
  · exact TSPShards.Lower.J3072.s1
  · exact TSPShards.Lower.J3072.s2
  · exact TSPShards.Lower.J3072.s3

/-- The 38 T shards of `m0652` pass. -/
theorem m0652_hT : ∀ k < 38, TSPCheck.T.range kappa0Fix64 c0Fix64
    ⟨1/200, 101/100, 11/2, 11/2, 6, 6, 1/50⟩ (m0652CutT k) (m0652CutT (k + 1))
    (m0652BT k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.Tb.s00
  · exact TSPShards.Lower.Tb.s01
  · exact TSPShards.Lower.Tb.s02
  · exact TSPShards.Lower.Tb.s03
  · exact TSPShards.Lower.Tb.s04
  · exact TSPShards.Lower.Tb.s05
  · exact TSPShards.Lower.Tb.s06
  · exact TSPShards.Lower.Tb.s07
  · exact TSPShards.Lower.Tb.s08
  · exact TSPShards.Lower.Tb.s09
  · exact TSPShards.Lower.Tb.s10
  · exact TSPShards.Lower.Tb.s11
  · exact TSPShards.Lower.Tb.s12
  · exact TSPShards.Lower.Tb.s13
  · exact TSPShards.Lower.Tb.s14
  · exact TSPShards.Lower.Tb.s15
  · exact TSPShards.Lower.Tb.s16
  · exact TSPShards.Lower.Tb.s17
  · exact TSPShards.Lower.Tb.s18
  · exact TSPShards.Lower.Tb.s19
  · exact TSPShards.Lower.Tb.s20
  · exact TSPShards.Lower.Tb.s21
  · exact TSPShards.Lower.Tb.s22
  · exact TSPShards.Lower.Tb.s23
  · exact TSPShards.Lower.Tb.s24
  · exact TSPShards.Lower.Tb.s25
  · exact TSPShards.Lower.Tb.s26
  · exact TSPShards.Lower.Tb.s27
  · exact TSPShards.Lower.Tb.s28
  · exact TSPShards.Lower.Tb.s29
  · exact TSPShards.Lower.Tb.s30
  · exact TSPShards.Lower.Tb.s31
  · exact TSPShards.Lower.Tb.s32
  · exact TSPShards.Lower.Tb.s33
  · exact TSPShards.Lower.Tb.s34
  · exact TSPShards.Lower.Tb.s35
  · exact TSPShards.Lower.Tb.s36
  · exact TSPShards.Lower.Tb.s37

/-- The constant of `m0652` (Theorem 4.1 with Propositions 5.3 and 6.7): `652 / 1000 ≤ 15/8 κ₀ +
c₀ - (J + 10^-20)/2 + T` with the sums of the shard bounds, which give `B = 0.6523565638`. -/
theorem m0652_value : (652 : ℝ) / 1000 ≤ 15 / 8 * kappa0 + c0 -
    (∑ k ∈ Finset.range 4, val (m0652BJ k) + 1 / 10 ^ 20) / 2 +
      ∑ k ∈ Finset.range 38, val (m0652BT k) := by
  rw [sum_val_getD m0652BJ _ (fun _ => rfl) 4 rfl,
    sum_val_getD m0652BT _ (fun _ => rfl) 38 rfl]
  norm_num [kappa0, c0]

/-- Eventual form of `m0652`: `652 / 1000 - ε ≤ E L_n / √n` for all large `n`, from the shards by
`eventually_lower_of_checks`. -/
theorem m0652_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    (652 : ℝ) / 1000 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_of_checks val_kappa0Fix64 val_c0Fix64 ⟨3072, 2048⟩
    ⟨1/200, 101/100, 11/2, 11/2, 6, 6, 1/50⟩ 4 38 m0652CutJ m0652CutT m0652BJ m0652BT
    (by norm_num) rfl rfl m0652CutJ_mono m0652CutT_mono m0652_hJ m0652_hT m0652_value

end TSPConstant.WP_N10
-- END gen_shards m0652 data

-- BEGIN gen_shards m0663 data
namespace TSPConstant.WP_N10c

open TSPCheck

/-- Cuts of the J shards of `m0663` (Proposition 5.3 (`prop:Jcells`) on J 49,152 × 32,768). -/
def m0663CutJ (k : ℕ) : ℕ :=
  List.getD
    [0, 1024, 1536, 2048, 2560, 3072, 3584, 4096, 4608, 5120, 5632, 6144, 6656, 7168, 7680, 8192,
     8704, 9216, 9728, 10240, 10752, 11264, 11776, 12288, 12800, 13312, 13824, 14336, 14848, 15360,
     15872, 16384, 16896, 17408, 17920, 18432, 18944, 19456, 19968, 20480, 20992, 21504, 22016,
     22528, 23040, 23552, 24064, 24576, 25088, 25600, 26112, 26624, 27136, 27648, 28160, 28672,
     29184, 29696, 30208, 30720, 31232, 31744, 32256, 32768, 33280, 33792, 34304, 34816, 35328,
     35840, 36352, 36864, 37376, 37888, 38912, 39424, 39936, 40448, 40960, 41472, 41984, 42496,
     43008, 43520, 44032, 44544, 45056, 45568, 46080, 46592, 47104, 47616, 48128, 48640, 49152]
    k 49152

/-- Bounds of the J shards of `m0663`, as bit patterns of doubles. -/
def m0663BJ (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4584736881531670431, 4585220081639549186, 4586486132207912377, 4587330269415750398,
     4587776494305516916, 4587861994619375353, 4587636793086811087, 4587161057575291634,
     4586500809571266313, 4585723002868087875, 4584890832425089185, 4583455230852213082,
     4581885615009725374, 4580474102141894401, 4578361502882036322, 4576395585769558230,
     4574071868157455654, 4571738215400289199, 4568897217001562026, 4566302581336877456,
     4563008729651000517, 4559558809406778628, 4556044789841314856, 4552376724476359659,
     4548469224982294591, 4544194032720292304, 4539665274445330435, 4534810206287767743,
     4529621413226001794, 4524207324101385998, 4518657806343461497, 4513065878612571683,
     4506925736800819155, 4500533009432374344, 4494255516401797245, 4487167246993734663,
     4480291387243263226, 4472906772598864192, 4465229908805085836, 4457568407232167651,
     4449684823521603202, 4441198704080318474, 4432554675403870673, 4423713415600965590,
     4414657138661817652, 4405391475997979949, 4395945640649459385, 4386226270225171592,
     4375919542876150010, 4365570897551646696, 4355279372725406276, 4344263111590926434,
     4333297866838905013, 4321971824937174148, 4310547259887837403, 4298606299978518528,
     4286827463859690922, 4274513197901497989, 4261864119637638078, 4249106281289049294,
     4236167853919609865, 4222990451778320458, 4209538946496281776, 4195806844093746871,
     4181818829170367489, 4167625040693794529, 4153292791954770310, 4138895929927194104,
     4123710467763479786, 4108559334492648605, 4093446509632489436, 4077539963765666221,
     4062015679701944183, 4046115112324867298, 4013002397597351323, 3995981195414215393,
     3978916281620803537, 3961728150914212830, 3944338067499648941, 3926684957091526039,
     3908730304631274742, 3890468045778692168, 3871924965582466995, 3853155245110595073,
     3834231784948670227, 3815234705428991769, 3795945232230750288, 3776099363006556820,
     3756470121800593819, 3736220493013639176, 3716052287520170092, 3695342567074862463,
     3674941852307080150, 3653604066564976636] k 0)

/-- The cuts of the J shards of `m0663` are monotone. -/
theorem m0663CutJ_mono : Monotone m0663CutJ :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 94 J shards of `m0663` pass. -/
theorem m0663_hJ : ∀ k < 94,
    TSPCheck.J.rowsFast ⟨49152, 32768⟩ (m0663CutJ k) (m0663CutJ (k + 1)) (m0663BJ k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.JF49152.s00
  · exact TSPShards.Lower.JF49152.s01
  · exact TSPShards.Lower.JF49152.s02
  · exact TSPShards.Lower.JF49152.s03
  · exact TSPShards.Lower.JF49152.s04
  · exact TSPShards.Lower.JF49152.s05
  · exact TSPShards.Lower.JF49152.s06
  · exact TSPShards.Lower.JF49152.s07
  · exact TSPShards.Lower.JF49152.s08
  · exact TSPShards.Lower.JF49152.s09
  · exact TSPShards.Lower.JF49152.s10
  · exact TSPShards.Lower.JF49152.s11
  · exact TSPShards.Lower.JF49152.s12
  · exact TSPShards.Lower.JF49152.s13
  · exact TSPShards.Lower.JF49152.s14
  · exact TSPShards.Lower.JF49152.s15
  · exact TSPShards.Lower.JF49152.s16
  · exact TSPShards.Lower.JF49152.s17
  · exact TSPShards.Lower.JF49152.s18
  · exact TSPShards.Lower.JF49152.s19
  · exact TSPShards.Lower.JF49152.s20
  · exact TSPShards.Lower.JF49152.s21
  · exact TSPShards.Lower.JF49152.s22
  · exact TSPShards.Lower.JF49152.s23
  · exact TSPShards.Lower.JF49152.s24
  · exact TSPShards.Lower.JF49152.s25
  · exact TSPShards.Lower.JF49152.s26
  · exact TSPShards.Lower.JF49152.s27
  · exact TSPShards.Lower.JF49152.s28
  · exact TSPShards.Lower.JF49152.s29
  · exact TSPShards.Lower.JF49152.s30
  · exact TSPShards.Lower.JF49152.s31
  · exact TSPShards.Lower.JF49152.s32
  · exact TSPShards.Lower.JF49152.s33
  · exact TSPShards.Lower.JF49152.s34
  · exact TSPShards.Lower.JF49152.s35
  · exact TSPShards.Lower.JF49152.s36
  · exact TSPShards.Lower.JF49152.s37
  · exact TSPShards.Lower.JF49152.s38
  · exact TSPShards.Lower.JF49152.s39
  · exact TSPShards.Lower.JF49152.s40
  · exact TSPShards.Lower.JF49152.s41
  · exact TSPShards.Lower.JF49152.s42
  · exact TSPShards.Lower.JF49152.s43
  · exact TSPShards.Lower.JF49152.s44
  · exact TSPShards.Lower.JF49152.s45
  · exact TSPShards.Lower.JF49152.s46
  · exact TSPShards.Lower.JF49152.s47
  · exact TSPShards.Lower.JF49152.s48
  · exact TSPShards.Lower.JF49152.s49
  · exact TSPShards.Lower.JF49152.s50
  · exact TSPShards.Lower.JF49152.s51
  · exact TSPShards.Lower.JF49152.s52
  · exact TSPShards.Lower.JF49152.s53
  · exact TSPShards.Lower.JF49152.s54
  · exact TSPShards.Lower.JF49152.s55
  · exact TSPShards.Lower.JF49152.s56
  · exact TSPShards.Lower.JF49152.s57
  · exact TSPShards.Lower.JF49152.s58
  · exact TSPShards.Lower.JF49152.s59
  · exact TSPShards.Lower.JF49152.s60
  · exact TSPShards.Lower.JF49152.s61
  · exact TSPShards.Lower.JF49152.s62
  · exact TSPShards.Lower.JF49152.s63
  · exact TSPShards.Lower.JF49152.s64
  · exact TSPShards.Lower.JF49152.s65
  · exact TSPShards.Lower.JF49152.s66
  · exact TSPShards.Lower.JF49152.s67
  · exact TSPShards.Lower.JF49152.s68
  · exact TSPShards.Lower.JF49152.s69
  · exact TSPShards.Lower.JF49152.s70
  · exact TSPShards.Lower.JF49152.s71
  · exact TSPShards.Lower.JF49152.s72
  · exact TSPShards.Lower.JF49152.s73
  · exact TSPShards.Lower.JF49152.s74
  · exact TSPShards.Lower.JF49152.s75
  · exact TSPShards.Lower.JF49152.s76
  · exact TSPShards.Lower.JF49152.s77
  · exact TSPShards.Lower.JF49152.s78
  · exact TSPShards.Lower.JF49152.s79
  · exact TSPShards.Lower.JF49152.s80
  · exact TSPShards.Lower.JF49152.s81
  · exact TSPShards.Lower.JF49152.s82
  · exact TSPShards.Lower.JF49152.s83
  · exact TSPShards.Lower.JF49152.s84
  · exact TSPShards.Lower.JF49152.s85
  · exact TSPShards.Lower.JF49152.s86
  · exact TSPShards.Lower.JF49152.s87
  · exact TSPShards.Lower.JF49152.s88
  · exact TSPShards.Lower.JF49152.s89
  · exact TSPShards.Lower.JF49152.s90
  · exact TSPShards.Lower.JF49152.s91
  · exact TSPShards.Lower.JF49152.s92
  · exact TSPShards.Lower.JF49152.s93

/-- The sum of the J bounds of `m0663` is at most `5879897802571413982365469 / 10^25` (exact in
natural numbers). -/
theorem m0663_sumJ :
    ∑ k ∈ Finset.range 94, WP_N11.fval (m0663BJ k) ≤ (5879897802571413982365469 : ℝ) / 10 ^ 25 :=
  sum_fval_le _ _ (fun _ => rfl) 94 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The J bound of `m0663` (Proposition 5.3 (`prop:Jcells`) with Lemma 5.2). -/
theorem m0663_J : J_def kappa0 c0 ≤ (5879897802571413982365469 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20 := by
  have h :=
    J_def_le_of_rowsFast ⟨49152, 32768⟩ 94 m0663CutJ m0663BJ (by norm_num) rfl rfl m0663CutJ_mono
      m0663_hJ
  linarith [m0663_sumJ]

/-- Cuts of the T shards of `m0663` (Proposition 6.7 (`prop:Tcells`) on T-c). -/
def m0663CutT (k : ℕ) : ℕ :=
  List.getD
    [4, 33, 56, 78, 97, 113, 127, 140, 152, 162, 173, 184, 195, 206, 228, 273, 316, 362, 410, 457,
     500, 533] k 533

/-- Bounds of the T shards of `m0663`, as bit patterns of doubles. -/
def m0663BT (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4552325609748962506, 4567145762275709885, 4568521152493220226, 4567321443770562442,
     4565348418132689693, 4563534930432204218, 4562404739510699204, 4560761575212560655,
     4558705078403715108, 4558529598610053338, 4557848474796654921, 4556851428680287960,
     4555791714719072044, 4558884148375351600, 4560762507779531959, 4556715454979838131,
     4553326665789000444, 4549175282479521877, 4544591583517768574, 4539788509817692259,
     4534174867599967832] k 0)

/-- The cuts of the T shards of `m0663` are monotone. -/
theorem m0663CutT_mono : Monotone m0663CutT :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 21 T shards of `m0663` pass. -/
theorem m0663_hT : ∀ k < 21,
    TSPCheck.T.rangeFast ⟨3/1000, 251/250, 11/2, 10053/10000, 7, 6, 1/100⟩ (m0663CutT k)
      (m0663CutT (k + 1)) (m0663BT k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFc.s00
  · exact TSPShards.Lower.TFc.s01
  · exact TSPShards.Lower.TFc.s02
  · exact TSPShards.Lower.TFc.s03
  · exact TSPShards.Lower.TFc.s04
  · exact TSPShards.Lower.TFc.s05
  · exact TSPShards.Lower.TFc.s06
  · exact TSPShards.Lower.TFc.s07
  · exact TSPShards.Lower.TFc.s08
  · exact TSPShards.Lower.TFc.s09
  · exact TSPShards.Lower.TFc.s10
  · exact TSPShards.Lower.TFc.s11
  · exact TSPShards.Lower.TFc.s12
  · exact TSPShards.Lower.TFc.s13
  · exact TSPShards.Lower.TFc.s14
  · exact TSPShards.Lower.TFc.s15
  · exact TSPShards.Lower.TFc.s16
  · exact TSPShards.Lower.TFc.s17
  · exact TSPShards.Lower.TFc.s18
  · exact TSPShards.Lower.TFc.s19
  · exact TSPShards.Lower.TFc.s20

/-- The sum of the T bounds of `m0663` is at least `171293113815653785675656 / 10^25` (exact in
natural numbers). -/
theorem m0663_sumT :
    (171293113815653785675656 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 21, WP_N11.fval (m0663BT k) :=
  sum_fval_ge _ _ (fun _ => rfl) 21 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T bound of `m0663` (Proposition 6.7 (`prop:Tcells`)). -/
theorem m0663_T : ∃ C : TCells kappa0 c0, (171293113815653785675656 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    TCells_of_rangesFast ⟨3/1000, 251/250, 11/2, 10053/10000, 7, 6, 1/100⟩ 21 m0663CutT m0663BT
      m0663CutT_mono m0663_hT
  exact ⟨C, le_trans m0663_sumT hC⟩

/-- Cuts of the T2 shards of `m0663` (Proposition 8.12 (`prop:cells2`) on T2 h = 2^-7). -/
def m0663CutT2 (k : ℕ) : ℕ :=
  List.getD
    [4, 9, 16, 22, 29, 34, 38, 42, 45, 48, 51, 54, 55, 56, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67,
     68, 70, 73, 76, 78, 79, 80, 81, 82, 83, 84, 86, 88, 90, 91, 92, 93, 94, 95, 97, 99, 101, 103,
     105, 107, 109, 111, 113, 115, 117, 119, 121, 123, 125, 127, 129, 131, 134, 138, 141, 143, 145,
     147, 149, 151, 153, 155, 157, 160, 163, 166, 169, 172, 175, 178, 181, 184, 188, 192, 195, 198,
     201, 205, 210, 215, 220, 225, 230] k 230

/-- Bounds of the T2 shards of `m0663`, as bit patterns of doubles. -/
def m0663BT2 (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4022093423549819365, 4443585817098570439, 4511526155593991166, 4540467365726961492,
     4548991319449784584, 4551190590999808319, 4553362218683474690, 4552339009731735775,
     4552935195884255089, 4553196103669124217, 4553243979851021876, 4545754468738378008,
     4545727651144129720, 4550173502153888420, 4545597073594777122, 4545539962525483663,
     4545477338282330246, 4545409901021329421, 4545338314525752840, 4545263167922592073,
     4545184933782424554, 4545104088314028391, 4545021078615526504, 4544936293076780548,
     4549309953661877142, 4551567540736525570, 4551165659788537739, 4548561389330896061,
     4543793137275306358, 4543618314753621312, 4543444919882965243, 4543273107893254152,
     4543103016892877609, 4542934760826631861, 4547189886000935293, 4546865527850381870,
     4546549927416230339, 4541815308955764433, 4541664394933348652, 4541515828921910016,
     4541369629134799281, 4541225800767421155, 4545518424501148520, 4545245052446444988,
     4544981158315368781, 4544726654252534144, 4544481419021077246, 4544245302966394437,
     4543904245905319303, 4543467424036326340, 4543047718423019838, 4542644690219774921,
     4542257911624649591, 4541886932432564194, 4541531307535290892, 4541190588180820652,
     4540864322844512031, 4540552056073006400, 4540253342211993673, 4539967737050433832,
     4541881284797489880, 4543248512787428667, 4540603807828764985, 4537382483936023253,
     4536971189813193726, 4536579561337813943, 4536206860960739178, 4535852369976683622,
     4535515384006162111, 4535195232441892069, 4534657679035952771, 4536490102497753537,
     4535890748632515589, 4535338198518669738, 4534534373043880737, 4533599665755891932,
     4532742289536634283, 4531957360935246810, 4531240257187170700, 4530552031245316887,
     4531161564234673142, 4529848167713640937, 4526716829798581719, 4525683695670673005,
     4524224100915989630, 4524602227862620310, 4523764045591940721, 4521053584494372231,
     4517329279291360404, 4511807000499027472, 4501324077280159543] k 0)

/-- The cuts of the T2 shards of `m0663` are monotone. -/
theorem m0663CutT2_mono : Monotone m0663CutT2 :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 91 T2 shards of `m0663` pass. -/
theorem m0663_hT2 : ∀ k < 91,
    TSPCheck.T2.rangeFloat ⟨7, 1/400, 23/40, 1/50, 192⟩ (m0663CutT2 k) (m0663CutT2 (k + 1))
      (m0663BT2 k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T2h7.s00
  · exact TSPShards.Lower.T2h7.s01
  · exact TSPShards.Lower.T2h7.s02
  · exact TSPShards.Lower.T2h7.s03
  · exact TSPShards.Lower.T2h7.s04
  · exact TSPShards.Lower.T2h7.s05
  · exact TSPShards.Lower.T2h7.s06
  · exact TSPShards.Lower.T2h7.s07
  · exact TSPShards.Lower.T2h7.s08
  · exact TSPShards.Lower.T2h7.s09
  · exact TSPShards.Lower.T2h7.s10
  · exact TSPShards.Lower.T2h7.s11
  · exact TSPShards.Lower.T2h7.s12
  · exact TSPShards.Lower.T2h7.s13
  · exact TSPShards.Lower.T2h7.s14
  · exact TSPShards.Lower.T2h7.s15
  · exact TSPShards.Lower.T2h7.s16
  · exact TSPShards.Lower.T2h7.s17
  · exact TSPShards.Lower.T2h7.s18
  · exact TSPShards.Lower.T2h7.s19
  · exact TSPShards.Lower.T2h7.s20
  · exact TSPShards.Lower.T2h7.s21
  · exact TSPShards.Lower.T2h7.s22
  · exact TSPShards.Lower.T2h7.s23
  · exact TSPShards.Lower.T2h7.s24
  · exact TSPShards.Lower.T2h7.s25
  · exact TSPShards.Lower.T2h7.s26
  · exact TSPShards.Lower.T2h7.s27
  · exact TSPShards.Lower.T2h7.s28
  · exact TSPShards.Lower.T2h7.s29
  · exact TSPShards.Lower.T2h7.s30
  · exact TSPShards.Lower.T2h7.s31
  · exact TSPShards.Lower.T2h7.s32
  · exact TSPShards.Lower.T2h7.s33
  · exact TSPShards.Lower.T2h7.s34
  · exact TSPShards.Lower.T2h7.s35
  · exact TSPShards.Lower.T2h7.s36
  · exact TSPShards.Lower.T2h7.s37
  · exact TSPShards.Lower.T2h7.s38
  · exact TSPShards.Lower.T2h7.s39
  · exact TSPShards.Lower.T2h7.s40
  · exact TSPShards.Lower.T2h7.s41
  · exact TSPShards.Lower.T2h7.s42
  · exact TSPShards.Lower.T2h7.s43
  · exact TSPShards.Lower.T2h7.s44
  · exact TSPShards.Lower.T2h7.s45
  · exact TSPShards.Lower.T2h7.s46
  · exact TSPShards.Lower.T2h7.s47
  · exact TSPShards.Lower.T2h7.s48
  · exact TSPShards.Lower.T2h7.s49
  · exact TSPShards.Lower.T2h7.s50
  · exact TSPShards.Lower.T2h7.s51
  · exact TSPShards.Lower.T2h7.s52
  · exact TSPShards.Lower.T2h7.s53
  · exact TSPShards.Lower.T2h7.s54
  · exact TSPShards.Lower.T2h7.s55
  · exact TSPShards.Lower.T2h7.s56
  · exact TSPShards.Lower.T2h7.s57
  · exact TSPShards.Lower.T2h7.s58
  · exact TSPShards.Lower.T2h7.s59
  · exact TSPShards.Lower.T2h7.s60
  · exact TSPShards.Lower.T2h7.s61
  · exact TSPShards.Lower.T2h7.s62
  · exact TSPShards.Lower.T2h7.s63
  · exact TSPShards.Lower.T2h7.s64
  · exact TSPShards.Lower.T2h7.s65
  · exact TSPShards.Lower.T2h7.s66
  · exact TSPShards.Lower.T2h7.s67
  · exact TSPShards.Lower.T2h7.s68
  · exact TSPShards.Lower.T2h7.s69
  · exact TSPShards.Lower.T2h7.s70
  · exact TSPShards.Lower.T2h7.s71
  · exact TSPShards.Lower.T2h7.s72
  · exact TSPShards.Lower.T2h7.s73
  · exact TSPShards.Lower.T2h7.s74
  · exact TSPShards.Lower.T2h7.s75
  · exact TSPShards.Lower.T2h7.s76
  · exact TSPShards.Lower.T2h7.s77
  · exact TSPShards.Lower.T2h7.s78
  · exact TSPShards.Lower.T2h7.s79
  · exact TSPShards.Lower.T2h7.s80
  · exact TSPShards.Lower.T2h7.s81
  · exact TSPShards.Lower.T2h7.s82
  · exact TSPShards.Lower.T2h7.s83
  · exact TSPShards.Lower.T2h7.s84
  · exact TSPShards.Lower.T2h7.s85
  · exact TSPShards.Lower.T2h7.s86
  · exact TSPShards.Lower.T2h7.s87
  · exact TSPShards.Lower.T2h7.s88
  · exact TSPShards.Lower.T2h7.s89
  · exact TSPShards.Lower.T2h7.s90

/-- The sum of the T2 bounds of `m0663` is at least `55778565842627210415319 / 10^25` (exact in
natural numbers). -/
theorem m0663_sumT2 :
    (55778565842627210415319 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 91, WP_N11.fval (m0663BT2 k) :=
  sum_fval_ge _ _ (fun _ => rfl) 91 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T2 bound of `m0663` (Proposition 8.12 (`prop:cells2`)). -/
theorem m0663_T2 : ∃ C : T2Cells kappa0 c0, (55778565842627210415319 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    T2Cells_of_rangesFloat ⟨7, 1/400, 23/40, 1/50, 192⟩ 91 m0663CutT2 m0663BT2 m0663CutT2_mono
      m0663_hT2
  exact ⟨C, le_trans m0663_sumT2 hC⟩

/-- Cuts of the T3 shards of `m0663` (Proposition 8.18 (`prop:cells3`) on T3 h = 2^-5). -/
def m0663CutT3 (k : ℕ) : ℕ :=
  List.getD
    [15, 20, 25, 29, 34, 39, 45, 51, 57, 63, 69, 74, 79, 84, 89, 94, 99, 104, 109, 114, 119, 124,
     129, 134, 139, 144, 149, 154, 159, 165, 170, 175, 180, 185, 190, 196, 202, 208, 215, 221, 227,
     234, 241, 248, 255, 263, 271, 279, 287, 295, 304, 314, 325, 338, 351, 368, 385, 401] k 401

/-- Bounds of the T3 shards of `m0663`, as bit patterns of doubles. -/
def m0663BT3 (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4273888731034254582, 4392270996986832905, 4442838859773123772, 4481147301881247921,
     4504027625842890452, 4521229832129874971, 4531312735642408679, 4537339041978961632,
     4541045682463195922, 4543365865723018403, 4543299079046654260, 4544027179625353762,
     4544251150509020566, 4544270197166379314, 4544177993270246518, 4543888777508291136,
     4543458472604017119, 4542974388323933940, 4542465991339893153, 4541953196113030855,
     4541449379271925248, 4540963179034874740, 4540499714819614421, 4540061920224472813,
     4539651200634450836, 4538907214471139931, 4538194249124136184, 4537533352658130079,
     4538113353011097758, 4536251119592591952, 4535740433418832627, 4535270950029707349,
     4534554909827742744, 4533764121840122671, 4534342661584185899, 4533404780530022714,
     4532563002626054017, 4532689333056771735, 4531027810755439963, 4530249902889038894,
     4530362005420385694, 4529105110086560920, 4528009450068388670, 4527056589068636606,
     4526828469270924272, 4525708165295431521, 4524161909779869339, 4522861159753695838,
     4521771501476477733, 4520937963166103298, 4519692607491491554, 4518327526133787909,
     4517260986715405878, 4514120740675660648, 4512661328254988691, 4508078658197671264,
     4502101623108530699] k 0)

/-- The cuts of the T3 shards of `m0663` are monotone. -/
theorem m0663CutT3_mono : Monotone m0663CutT3 :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 57 T3 shards of `m0663` pass. -/
theorem m0663_hT3 : ∀ k < 57,
    TSPCheck.T3.rangeFloat ⟨5, 1/800, 1/2, 1/200, 1/25, 48⟩ (m0663CutT3 k) (m0663CutT3 (k + 1))
      (m0663BT3 k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T3h5.s00
  · exact TSPShards.Lower.T3h5.s01
  · exact TSPShards.Lower.T3h5.s02
  · exact TSPShards.Lower.T3h5.s03
  · exact TSPShards.Lower.T3h5.s04
  · exact TSPShards.Lower.T3h5.s05
  · exact TSPShards.Lower.T3h5.s06
  · exact TSPShards.Lower.T3h5.s07
  · exact TSPShards.Lower.T3h5.s08
  · exact TSPShards.Lower.T3h5.s09
  · exact TSPShards.Lower.T3h5.s10
  · exact TSPShards.Lower.T3h5.s11
  · exact TSPShards.Lower.T3h5.s12
  · exact TSPShards.Lower.T3h5.s13
  · exact TSPShards.Lower.T3h5.s14
  · exact TSPShards.Lower.T3h5.s15
  · exact TSPShards.Lower.T3h5.s16
  · exact TSPShards.Lower.T3h5.s17
  · exact TSPShards.Lower.T3h5.s18
  · exact TSPShards.Lower.T3h5.s19
  · exact TSPShards.Lower.T3h5.s20
  · exact TSPShards.Lower.T3h5.s21
  · exact TSPShards.Lower.T3h5.s22
  · exact TSPShards.Lower.T3h5.s23
  · exact TSPShards.Lower.T3h5.s24
  · exact TSPShards.Lower.T3h5.s25
  · exact TSPShards.Lower.T3h5.s26
  · exact TSPShards.Lower.T3h5.s27
  · exact TSPShards.Lower.T3h5.s28
  · exact TSPShards.Lower.T3h5.s29
  · exact TSPShards.Lower.T3h5.s30
  · exact TSPShards.Lower.T3h5.s31
  · exact TSPShards.Lower.T3h5.s32
  · exact TSPShards.Lower.T3h5.s33
  · exact TSPShards.Lower.T3h5.s34
  · exact TSPShards.Lower.T3h5.s35
  · exact TSPShards.Lower.T3h5.s36
  · exact TSPShards.Lower.T3h5.s37
  · exact TSPShards.Lower.T3h5.s38
  · exact TSPShards.Lower.T3h5.s39
  · exact TSPShards.Lower.T3h5.s40
  · exact TSPShards.Lower.T3h5.s41
  · exact TSPShards.Lower.T3h5.s42
  · exact TSPShards.Lower.T3h5.s43
  · exact TSPShards.Lower.T3h5.s44
  · exact TSPShards.Lower.T3h5.s45
  · exact TSPShards.Lower.T3h5.s46
  · exact TSPShards.Lower.T3h5.s47
  · exact TSPShards.Lower.T3h5.s48
  · exact TSPShards.Lower.T3h5.s49
  · exact TSPShards.Lower.T3h5.s50
  · exact TSPShards.Lower.T3h5.s51
  · exact TSPShards.Lower.T3h5.s52
  · exact TSPShards.Lower.T3h5.s53
  · exact TSPShards.Lower.T3h5.s54
  · exact TSPShards.Lower.T3h5.s55
  · exact TSPShards.Lower.T3h5.s56

/-- The sum of the T3 bounds of `m0663` is at least `11725252133847196980882 / 10^25` (exact in
natural numbers). -/
theorem m0663_sumT3 :
    (11725252133847196980882 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 57, WP_N11.fval (m0663BT3 k) :=
  sum_fval_ge _ _ (fun _ => rfl) 57 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T3 bound of `m0663` (Proposition 8.18 (`prop:cells3`)). -/
theorem m0663_T3 : ∃ C : T3Cells kappa0 c0, (11725252133847196980882 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    T3Cells_of_rangesFloat ⟨5, 1/800, 1/2, 1/200, 1/25, 48⟩ 57 m0663CutT3 m0663BT3 m0663CutT3_mono
      m0663_hT3
  exact ⟨C, le_trans m0663_sumT3 hC⟩

/-- Cuts of the A shards of `m0663` (Proposition 8.24 (`prop:gapcells`) with (8.15) on gap h = 2^-7,
slices 0 to 32). -/
def m0663CutA (k : ℕ) : ℕ :=
  List.getD
    [0, 40480, 45760, 49280, 51040, 52800, 54560, 56320, 58080] k 58080

/-- Bounds of the A shards of `m0663`, as bit patterns of doubles. -/
def m0663BA (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4549679982058224461, 4550421767261462246, 4545894074350569494, 4539103973340977232,
     4536702989568837025, 4534398671304759094, 4531491040318929369, 4528279662262974758] k 0)

/-- The cuts of the A shards of `m0663` are monotone. -/
theorem m0663CutA_mono : Monotone m0663CutA :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 8 A shards of `m0663` pass. -/
theorem m0663_hA : ∀ k < 8,
    TSPCheck.GapFast.blockLevelsFloat ⟨4, 40, 44, 48, 7, 20, 30, [(10, 32), (9, 48), (8, 119)]⟩
      (m0663CutA k) (m0663CutA (k + 1)) 0
      (TSPCheck.Gap.nlev ⟨4, 40, 44, 48, 7, 20, 30, [(10, 32), (9, 48), (8, 119)]⟩) (m0663BA k) =
      true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.Ah7.s0
  · exact TSPShards.Lower.Ah7.s1
  · exact TSPShards.Lower.Ah7.s2
  · exact TSPShards.Lower.Ah7.s3
  · exact TSPShards.Lower.Ah7.s4
  · exact TSPShards.Lower.Ah7.s5
  · exact TSPShards.Lower.Ah7.s6
  · exact TSPShards.Lower.Ah7.s7

/-- The sum of the A bounds of `m0663` is at least `4839009854617689962018 / 10^25` (exact in
natural numbers). -/
theorem m0663_sumA :
    (4839009854617689962018 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 8, WP_N11.fval (m0663BA k) :=
  sum_fval_ge _ _ (fun _ => rfl) 8 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The A bound of `m0663` (Proposition 8.24 (`prop:gapcells`) with (8.15)). -/
theorem m0663_A : ∃ C : GapData kappa0 c0, (4839009854617689962018 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    GapData_of_fastBlocksFloat ⟨4, 40, 44, 48, 7, 20, 30, [(10, 32), (9, 48), (8, 119)]⟩ 8 m0663CutA
      m0663BA m0663CutA_mono m0663_hA
  exact ⟨C, le_trans m0663_sumA hC⟩

/-- Cuts of the M shards of `m0663` (Proposition 8.32 (`prop:Mcells`) on M h = 2^-3, 15 levels, θ =
0.02). -/
def m0663CutM (k : ℕ) : ℕ :=
  List.getD
    [0, 112] k 112

/-- Bounds of the M shards of `m0663`, as bit patterns of doubles. -/
def m0663BM (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4543259709135431990] k 0)

/-- The cuts of the M shards of `m0663` are monotone. -/
theorem m0663CutM_mono : Monotone m0663CutM :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The M shard of `m0663` passes. -/
theorem m0663_hM : ∀ k < 1,
    TSPCheck.Mbar.rangeFast ⟨3, 3, 1/50, 15, 1/50, 400⟩ (m0663CutM k) (m0663CutM (k + 1))
      (m0663BM k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.Mh3t.s0

/-- The sum of the M bounds of `m0663` is at least `551241206906021209309 / 10^25` (exact in natural
numbers). -/
theorem m0663_sumM :
    (551241206906021209309 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 1, WP_N11.fval (m0663BM k) :=
  sum_fval_ge _ _ (fun _ => rfl) 1 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The M bound of `m0663` (Proposition 8.32 (`prop:Mcells`)). -/
theorem m0663_M : ∃ C : MCells kappa0 c0, (551241206906021209309 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    WP_N8b.MCells_of_rangesFast ⟨3, 3, 1/50, 15, 1/50, 400⟩ 1 m0663CutM m0663BM m0663CutM_mono
      m0663_hM
  exact ⟨C, le_trans m0663_sumM hC⟩

/-- Cuts of the W shards of `m0663` (Proposition 8.47 (`prop:cells4`) on W n = 40, q = s = 2). -/
def m0663CutW (k : ℕ) : ℕ :=
  List.getD
    [0, 400, 800, 1600] k 1600

/-- Bounds of the W shards of `m0663`, as bit patterns of doubles. -/
def m0663BW (k : ℕ) : Float :=
  Float.ofBits (List.getD
    [4533366060738276548, 4543316913411706742, 4548924537674323423] k 0)

/-- The cuts of the W shards of `m0663` are monotone. -/
theorem m0663CutW_mono : Monotone m0663CutW :=
  WP_N10.monotone_getD _ _ (by decide +kernel) (by decide +kernel)

/-- The 3 W shards of `m0663` pass. -/
theorem m0663_hW : ∀ k < 3,
    TSPCheck.WFast.rangeFloat ⟨40, 2, 2, 2/25, 203/200, 5/2⟩ (m0663CutW k) (m0663CutW (k + 1))
      (m0663BW k) = true := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.Wn40.s0
  · exact TSPShards.Lower.Wn40.s1
  · exact TSPShards.Lower.Wn40.s2

/-- The sum of the W bounds of `m0663` is at least `1976924218357082747832 / 10^25` (exact in
natural numbers). -/
theorem m0663_sumW :
    (1976924218357082747832 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 3, WP_N11.fval (m0663BW k) :=
  sum_fval_ge _ _ (fun _ => rfl) 3 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The W bound of `m0663` (Proposition 8.47 (`prop:cells4`)). -/
theorem m0663_W : (1976924218357082747832 : ℝ) / 10 ^ 25 ≤ W_def kappa0 c0 :=
  le_trans m0663_sumW (
    W_def_ge_of_rangesFast ⟨40, 2, 2, 2/25, 203/200, 5/2⟩ 3 m0663CutW m0663BW m0663CutW_mono
      m0663_hW)

/-- The constant of `m0663` (Theorem 8.49 with the bounds of the shards): `663 / 1000 ≤ 15/8 κ₀ +
c₀ - (J + 10^-20)/2 + ...`, which gives `B = 0.6631215206`. -/
theorem m0663_value : (663 : ℝ) / 1000 ≤ 15 / 8 * kappa0 + c0 -
    ((5879897802571413982365469 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20) / 2 +
      ((171293113815653785675656 : ℝ) / 10 ^ 25 +
        (55778565842627210415319 : ℝ) / 10 ^ 25 +
        (11725252133847196980882 : ℝ) / 10 ^ 25 +
        (4839009854617689962018 : ℝ) / 10 ^ 25 +
        (551241206906021209309 : ℝ) / 10 ^ 25 +
        (1976924218357082747832 : ℝ) / 10 ^ 25) := by
  norm_num [kappa0, c0]

/-- Eventual form of `m0663`: `663 / 1000 - ε ≤ E L_n / √n` for all large `n`, from the shards by
`eventually_lower_B5_of_bounds`. -/
theorem m0663_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    (663 : ℝ) / 1000 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  eventually_lower_B5_of_bounds m0663_J m0663_T m0663_T2 m0663_T3 m0663_A m0663_M m0663_W
    (by linarith [m0663_value])

/-- L form of `m0663`: `663 / 1000 ≤ β` for every BHH constant `β`, from the eventual form. -/
theorem m0663_lower (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (663 : ℝ) / 1000 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ m0663_eventually

end TSPConstant.WP_N10c
-- END gen_shards m0663 data

-- BEGIN gen_shards m06656 data
namespace TSPConstant.WP_N10d

open TSPCheck TSPConstant.WP_N10c

/-- Two families of checks joined: `∀ k < m` and `∀ k < n` shifted by `m` give `∀ k < m + n` (the
chunks of the shard checks of `m06656`). -/
theorem m06656_ltAdd {P : ℕ → Prop} {m n : ℕ} (h1 : ∀ k < m, P k) (h2 : ∀ k < n, P (m + k)) :
    ∀ k < m + n, P k := by
  intro k hk
  rcases Nat.lt_or_ge k m with h | h
  · exact h1 k h
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact h2 j (by omega)
set_option maxRecDepth 100000 in
/-- Cuts of the J shards of `m06656` (Proposition 5.3 (`prop:Jcells`) on J 393,216 × 262,144). -/
def m06656CutsJ : List ℕ :=
    [0, 4864, 8320, 11456, 14336, 17152, 19904, 22528, 25088, 27648, 30144, 32640, 35072, 37504,
     39872, 42240, 44608, 46976, 49344, 51648, 53952, 56256, 58560, 60864, 63168, 65472, 67776,
     70016, 72256, 74496, 76736, 78976, 81216, 83456, 85696, 87936, 90176, 92416, 94656, 96832,
     99008, 101184, 103360, 105536, 107712, 109888, 112064, 114240, 116416, 118592, 120768, 122944,
     125120, 127296, 129472, 131648, 133824, 136000, 138176, 140352, 142528, 144704, 146880, 149056,
     151232, 153344, 155456, 157568, 159680, 161792, 163904, 166016, 168128, 170240, 172352, 174464,
     176576, 178688, 180800, 182912, 185024, 187136, 189248, 191360, 193472, 195584, 197696, 199808,
     201920, 204032, 206144, 208256, 210368, 212480, 214592, 216704, 218816, 220928, 223040, 225152,
     227264, 229376, 231488, 233600, 235712, 237824, 239936, 242048, 244160, 246272, 248384, 250496,
     252608, 254720, 256832, 258944, 261056, 263168, 265280, 267392, 269504, 271616, 273728, 275840,
     277952, 280064, 282176, 284288, 286400, 288512, 290624, 292736, 294848, 296960, 299072, 301184,
     303296, 305408, 307520, 309632, 311744, 313856, 315968, 318080, 320192, 322304, 324416, 326528,
     328640, 330688, 332736, 334784, 336832, 338880, 340928, 342976, 345024, 347072, 349120, 351168,
     353216, 355264, 357312, 359360, 361408, 363456, 365504, 367552, 369600, 371648, 373696, 375744,
     377792, 379840, 381888, 383936, 385984, 388032, 390080, 392128, 393216]

/-- The cut function of the J shards of `m06656`. -/
def m06656CutJ (k : ℕ) : ℕ :=
  List.getD m06656CutsJ k 393216

set_option maxRecDepth 100000 in
/-- Bounds of the J shards of `m06656`, as bit patterns of doubles. -/
def m06656BitsJ : List UInt64 :=
    [4577942743510446443, 4581682500139303566, 4583216843760017131, 4584006134266914839,
     4584746311047954772, 4584992753639288017, 4584979141996153812, 4584964316302642486,
     4584980194950879619, 4584801532178257727, 4584680383285526067, 4584127689643319372,
     4583710469133553121, 4583033696874659627, 4582527869553314656, 4581989926807395164,
     4581433626608309046, 4580871671657613775, 4580196784354557012, 4579208404539773991,
     4578228000448257842, 4577303822154051875, 4576445267372552467, 4575658899473836814,
     4574239947383776966, 4572992021434322163, 4571779231815631596, 4570621624941672735,
     4569081566150793770, 4567766463558154817, 4566656083003770381, 4564808221831754518,
     4563278042034760523, 4561912435644285130, 4559898005950211239, 4558291713807139707,
     4556408539596140041, 4554436063333945669, 4552486216473355414, 4550288850950106523,
     4548609410714611417, 4546110471976242377, 4544257786309199293, 4541667462004663480,
     4539699096111044827, 4536949211820716275, 4534777934262692578, 4531980045205405690,
     4529465300740415240, 4526814570800272141, 4523925186988239564, 4521439765525218886,
     4518268870434284869, 4515282944127907334, 4512604371947922235, 4509184723428856486,
     4505948405953171416, 4502907586910187528, 4499582270964247479, 4496011932262736867,
     4492539121300236433, 4489156273506997247, 4485718305643839373, 4481844747300326014,
     4477862136033695115, 4474115954158257270, 4470392673009620799, 4466678058330894759,
     4462956003400232531, 4458886329049771208, 4454739471688936519, 4450561906518867490,
     4446344864467722739, 4442080333541875066, 4437761427378506673, 4433382719211785658,
     4428940501915277301, 4424432977263051377, 4419860338950113380, 4415224760233159099,
     4410530275999707766, 4405782584823646284, 4400988763705760162, 4396156930041795170,
     4391295861663897386, 4386323198819356416, 4381041877577307133, 4375755192441770140,
     4370478737576102759, 4365226224269238082, 4360009125271512708, 4354692226610540051,
     4348952937735642168, 4343324521049939439, 4337811185161389225, 4332363731008614703,
     4326296616653340107, 4320443586262935200, 4314789778447868554, 4308690591951099789,
     4302575622036611243, 4296747286677151744, 4290404035009005509, 4284171136007701300,
     4278168823211292342, 4271508553128224814, 4265330335033723378, 4258676306494777961,
     4252219310045116363, 4245601983902030103, 4238917278839183530, 4232236757943829269,
     4225400723928322798, 4218564734462979294, 4211671619637622110, 4204608866494752511,
     4197762898043822577, 4190450048005898900, 4183714586312797674, 4176400674740985849,
     4170177494242795275, 4164455859246429558, 4161074025123500017, 4158989240776995338,
     4158328316014480996, 4158120840957325256, 4158056348610463273, 4158036497684543634,
     4158030447233347284, 4158028621103177133, 4158028075323539316, 4158027913795792907,
     4158027866456284807, 4158027852717383516, 4158027848768877292, 4158027847645124750,
     4158027847328409879, 4158027847240014724, 4158027847215582988, 4158027847208895734,
     4158027847207083088, 4158027847206596511, 4158027847206467160, 4158027847206433107,
     4158027847206424229, 4158027847206421936, 4158027847206421350, 4158027847206421202,
     4158027847206421164, 4158027847206421155, 4158027847206421153, 4158027847206421152,
     4158027847206421152, 4158027847206421152, 4158027847206421152, 4158027847206421152,
     4158027847206421152, 4158027847206421152, 4158027847206421152, 4158027847206421152,
     4158027847206421152, 4158027847206421152, 4158027847206421152, 4158027847206421152,
     4158027847206421152, 4158027847206421152, 4158027847206421152, 4158027847206421152,
     4158027847206421152, 4158027847206421152, 4158027847206421152, 4158027847206421152,
     4158027847206421152, 4158027847206421152, 4158027847206421152, 4158027847206421152,
     4158027847206421152, 4158027847206421152, 4158027847206421152, 4158027847206421152]

/-- The bounds of the J shards of `m06656` as doubles. -/
def m06656BJ (k : ℕ) : Float :=
  Float.ofBits (List.getD m06656BitsJ k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The cuts of the J shards of `m06656` are monotone. -/
theorem m06656CutJ_mono : Monotone m06656CutJ :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

/-- The check of shard `k` of the J shards of `m06656`. -/
def m06656PJ (k : ℕ) : Prop :=
  TSPCheck.J.rowsFast ⟨393216, 262144⟩ (m06656CutJ k) (m06656CutJ (k + 1)) (m06656BJ k) = true

set_option maxRecDepth 100000 in
/-- The J shards 0 to 63 of `m06656` pass. -/
theorem m06656_hJ_0 : ∀ k < 64, m06656PJ k := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.JF393216.s000
  · exact TSPShards.Lower.JF393216.s001
  · exact TSPShards.Lower.JF393216.s002
  · exact TSPShards.Lower.JF393216.s003
  · exact TSPShards.Lower.JF393216.s004
  · exact TSPShards.Lower.JF393216.s005
  · exact TSPShards.Lower.JF393216.s006
  · exact TSPShards.Lower.JF393216.s007
  · exact TSPShards.Lower.JF393216.s008
  · exact TSPShards.Lower.JF393216.s009
  · exact TSPShards.Lower.JF393216.s010
  · exact TSPShards.Lower.JF393216.s011
  · exact TSPShards.Lower.JF393216.s012
  · exact TSPShards.Lower.JF393216.s013
  · exact TSPShards.Lower.JF393216.s014
  · exact TSPShards.Lower.JF393216.s015
  · exact TSPShards.Lower.JF393216.s016
  · exact TSPShards.Lower.JF393216.s017
  · exact TSPShards.Lower.JF393216.s018
  · exact TSPShards.Lower.JF393216.s019
  · exact TSPShards.Lower.JF393216.s020
  · exact TSPShards.Lower.JF393216.s021
  · exact TSPShards.Lower.JF393216.s022
  · exact TSPShards.Lower.JF393216.s023
  · exact TSPShards.Lower.JF393216.s024
  · exact TSPShards.Lower.JF393216.s025
  · exact TSPShards.Lower.JF393216.s026
  · exact TSPShards.Lower.JF393216.s027
  · exact TSPShards.Lower.JF393216.s028
  · exact TSPShards.Lower.JF393216.s029
  · exact TSPShards.Lower.JF393216.s030
  · exact TSPShards.Lower.JF393216.s031
  · exact TSPShards.Lower.JF393216.s032
  · exact TSPShards.Lower.JF393216.s033
  · exact TSPShards.Lower.JF393216.s034
  · exact TSPShards.Lower.JF393216.s035
  · exact TSPShards.Lower.JF393216.s036
  · exact TSPShards.Lower.JF393216.s037
  · exact TSPShards.Lower.JF393216.s038
  · exact TSPShards.Lower.JF393216.s039
  · exact TSPShards.Lower.JF393216.s040
  · exact TSPShards.Lower.JF393216.s041
  · exact TSPShards.Lower.JF393216.s042
  · exact TSPShards.Lower.JF393216.s043
  · exact TSPShards.Lower.JF393216.s044
  · exact TSPShards.Lower.JF393216.s045
  · exact TSPShards.Lower.JF393216.s046
  · exact TSPShards.Lower.JF393216.s047
  · exact TSPShards.Lower.JF393216.s048
  · exact TSPShards.Lower.JF393216.s049
  · exact TSPShards.Lower.JF393216.s050
  · exact TSPShards.Lower.JF393216.s051
  · exact TSPShards.Lower.JF393216.s052
  · exact TSPShards.Lower.JF393216.s053
  · exact TSPShards.Lower.JF393216.s054
  · exact TSPShards.Lower.JF393216.s055
  · exact TSPShards.Lower.JF393216.s056
  · exact TSPShards.Lower.JF393216.s057
  · exact TSPShards.Lower.JF393216.s058
  · exact TSPShards.Lower.JF393216.s059
  · exact TSPShards.Lower.JF393216.s060
  · exact TSPShards.Lower.JF393216.s061
  · exact TSPShards.Lower.JF393216.s062
  · exact TSPShards.Lower.JF393216.s063

set_option maxRecDepth 100000 in
/-- The J shards 64 to 127 of `m06656` pass. -/
theorem m06656_hJ_1 : ∀ k < 64, m06656PJ (64 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.JF393216.s064
  · exact TSPShards.Lower.JF393216.s065
  · exact TSPShards.Lower.JF393216.s066
  · exact TSPShards.Lower.JF393216.s067
  · exact TSPShards.Lower.JF393216.s068
  · exact TSPShards.Lower.JF393216.s069
  · exact TSPShards.Lower.JF393216.s070
  · exact TSPShards.Lower.JF393216.s071
  · exact TSPShards.Lower.JF393216.s072
  · exact TSPShards.Lower.JF393216.s073
  · exact TSPShards.Lower.JF393216.s074
  · exact TSPShards.Lower.JF393216.s075
  · exact TSPShards.Lower.JF393216.s076
  · exact TSPShards.Lower.JF393216.s077
  · exact TSPShards.Lower.JF393216.s078
  · exact TSPShards.Lower.JF393216.s079
  · exact TSPShards.Lower.JF393216.s080
  · exact TSPShards.Lower.JF393216.s081
  · exact TSPShards.Lower.JF393216.s082
  · exact TSPShards.Lower.JF393216.s083
  · exact TSPShards.Lower.JF393216.s084
  · exact TSPShards.Lower.JF393216.s085
  · exact TSPShards.Lower.JF393216.s086
  · exact TSPShards.Lower.JF393216.s087
  · exact TSPShards.Lower.JF393216.s088
  · exact TSPShards.Lower.JF393216.s089
  · exact TSPShards.Lower.JF393216.s090
  · exact TSPShards.Lower.JF393216.s091
  · exact TSPShards.Lower.JF393216.s092
  · exact TSPShards.Lower.JF393216.s093
  · exact TSPShards.Lower.JF393216.s094
  · exact TSPShards.Lower.JF393216.s095
  · exact TSPShards.Lower.JF393216.s096
  · exact TSPShards.Lower.JF393216.s097
  · exact TSPShards.Lower.JF393216.s098
  · exact TSPShards.Lower.JF393216.s099
  · exact TSPShards.Lower.JF393216.s100
  · exact TSPShards.Lower.JF393216.s101
  · exact TSPShards.Lower.JF393216.s102
  · exact TSPShards.Lower.JF393216.s103
  · exact TSPShards.Lower.JF393216.s104
  · exact TSPShards.Lower.JF393216.s105
  · exact TSPShards.Lower.JF393216.s106
  · exact TSPShards.Lower.JF393216.s107
  · exact TSPShards.Lower.JF393216.s108
  · exact TSPShards.Lower.JF393216.s109
  · exact TSPShards.Lower.JF393216.s110
  · exact TSPShards.Lower.JF393216.s111
  · exact TSPShards.Lower.JF393216.s112
  · exact TSPShards.Lower.JF393216.s113
  · exact TSPShards.Lower.JF393216.s114
  · exact TSPShards.Lower.JF393216.s115
  · exact TSPShards.Lower.JF393216.s116
  · exact TSPShards.Lower.JF393216.s117
  · exact TSPShards.Lower.JF393216.s118
  · exact TSPShards.Lower.JF393216.s119
  · exact TSPShards.Lower.JF393216.s120
  · exact TSPShards.Lower.JF393216.s121
  · exact TSPShards.Lower.JF393216.s122
  · exact TSPShards.Lower.JF393216.s123
  · exact TSPShards.Lower.JF393216.s124
  · exact TSPShards.Lower.JF393216.s125
  · exact TSPShards.Lower.JF393216.s126
  · exact TSPShards.Lower.JF393216.s127

set_option maxRecDepth 100000 in
/-- The J shards 128 to 179 of `m06656` pass. -/
theorem m06656_hJ_2 : ∀ k < 52, m06656PJ (128 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.JF393216.s128
  · exact TSPShards.Lower.JF393216.s129
  · exact TSPShards.Lower.JF393216.s130
  · exact TSPShards.Lower.JF393216.s131
  · exact TSPShards.Lower.JF393216.s132
  · exact TSPShards.Lower.JF393216.s133
  · exact TSPShards.Lower.JF393216.s134
  · exact TSPShards.Lower.JF393216.s135
  · exact TSPShards.Lower.JF393216.s136
  · exact TSPShards.Lower.JF393216.s137
  · exact TSPShards.Lower.JF393216.s138
  · exact TSPShards.Lower.JF393216.s139
  · exact TSPShards.Lower.JF393216.s140
  · exact TSPShards.Lower.JF393216.s141
  · exact TSPShards.Lower.JF393216.s142
  · exact TSPShards.Lower.JF393216.s143
  · exact TSPShards.Lower.JF393216.s144
  · exact TSPShards.Lower.JF393216.s145
  · exact TSPShards.Lower.JF393216.s146
  · exact TSPShards.Lower.JF393216.s147
  · exact TSPShards.Lower.JF393216.s148
  · exact TSPShards.Lower.JF393216.s149
  · exact TSPShards.Lower.JF393216.s150
  · exact TSPShards.Lower.JF393216.s151
  · exact TSPShards.Lower.JF393216.s152
  · exact TSPShards.Lower.JF393216.s153
  · exact TSPShards.Lower.JF393216.s154
  · exact TSPShards.Lower.JF393216.s155
  · exact TSPShards.Lower.JF393216.s156
  · exact TSPShards.Lower.JF393216.s157
  · exact TSPShards.Lower.JF393216.s158
  · exact TSPShards.Lower.JF393216.s159
  · exact TSPShards.Lower.JF393216.s160
  · exact TSPShards.Lower.JF393216.s161
  · exact TSPShards.Lower.JF393216.s162
  · exact TSPShards.Lower.JF393216.s163
  · exact TSPShards.Lower.JF393216.s164
  · exact TSPShards.Lower.JF393216.s165
  · exact TSPShards.Lower.JF393216.s166
  · exact TSPShards.Lower.JF393216.s167
  · exact TSPShards.Lower.JF393216.s168
  · exact TSPShards.Lower.JF393216.s169
  · exact TSPShards.Lower.JF393216.s170
  · exact TSPShards.Lower.JF393216.s171
  · exact TSPShards.Lower.JF393216.s172
  · exact TSPShards.Lower.JF393216.s173
  · exact TSPShards.Lower.JF393216.s174
  · exact TSPShards.Lower.JF393216.s175
  · exact TSPShards.Lower.JF393216.s176
  · exact TSPShards.Lower.JF393216.s177
  · exact TSPShards.Lower.JF393216.s178
  · exact TSPShards.Lower.JF393216.s179

/-- The 180 J shards of `m06656` pass (the 3 chunks joined). -/
theorem m06656_hJ : ∀ k < 180, m06656PJ k := by
  have h1 := m06656_ltAdd (P := m06656PJ) (m := 64) (n := 64) m06656_hJ_0 m06656_hJ_1
  have h2 := m06656_ltAdd (P := m06656PJ) (m := 128) (n := 52) h1 m06656_hJ_2
  exact h2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The sum of the J bounds of `m06656` is at most `5876787474867239987616910 / 10^25` (exact in
natural numbers). -/
theorem m06656_sumJ :
    ∑ k ∈ Finset.range 180, WP_N11.fval (m06656BJ k) ≤ (5876787474867239987616910 : ℝ) / 10 ^ 25 :=
  sum_fval_le _ _ (fun _ => rfl) 180 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The J bound of `m06656` (Proposition 5.3 (`prop:Jcells`) with Lemma 5.2). -/
theorem m06656_J : J_def kappa0 c0 ≤ (5876787474867239987616910 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20 := by
  have h :=
    J_def_le_of_rowsFast ⟨393216, 262144⟩ 180 m06656CutJ m06656BJ (by norm_num) rfl rfl
      m06656CutJ_mono m06656_hJ
  linarith [m06656_sumJ]

set_option maxRecDepth 100000 in
/-- Cuts of the T shards of `m06656` (Proposition 6.7 (`prop:Tcells`) on T-f). -/
def m06656CutsT : List ℕ :=
    [48, 50, 52, 54, 56, 58, 60, 62, 64, 66, 68, 70, 72, 74, 76, 78, 80, 82, 84, 86, 88, 90, 92, 94,
     96, 98, 100, 102, 104, 106, 108, 110, 112, 114, 116, 118, 120, 122, 124, 126, 128, 130, 132,
     134, 136, 138, 140, 142, 144, 146, 148, 150, 152, 154, 156, 158, 160, 162, 164, 166, 168, 170,
     172, 174, 176, 178, 180, 182, 184, 186, 188, 190, 192, 194, 196, 198, 200, 202, 204, 206, 208,
     210, 212, 214, 216, 218, 220, 222, 224, 226, 228, 230, 232, 234, 236, 238, 240, 242, 244, 246,
     248, 250, 252, 254, 256, 258, 260, 262, 264, 266, 267, 268, 269, 270, 271, 272, 273, 274, 275,
     276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294,
     295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313,
     314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 328, 329, 330, 331, 332,
     333, 334, 335, 336, 337, 338, 339, 340, 341, 342, 343, 344, 345, 346, 347, 348, 349, 350, 351,
     352, 353, 354, 355, 356, 357, 358, 359, 360, 361, 362, 363, 364, 365, 366, 367, 368, 369, 370,
     371, 372, 373, 374, 375, 376, 377, 378, 379, 380, 381, 382, 383, 384, 385, 386, 387, 388, 389,
     390, 391, 392, 393, 394, 395, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408,
     409, 410, 411, 412, 413, 414, 415, 416, 417, 418, 419, 420, 421, 422, 423, 424, 425, 426, 427,
     428, 429, 430, 431, 432, 433, 434, 435, 436, 437, 438, 439, 440, 441, 442, 443, 444, 445, 446,
     447, 448, 449, 450, 451, 452, 453, 454, 455, 456, 457, 458, 459, 460, 461, 462, 463, 464, 465,
     466, 467, 468, 469, 470, 471, 472, 473, 474, 475, 476, 477, 478, 479, 480, 481, 482, 483, 484,
     485, 486, 487, 488, 489, 490, 491, 492, 493, 494, 495, 496, 497, 498, 499, 500, 501, 502, 503,
     504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515, 516, 517, 518, 519, 520, 521, 522,
     523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540, 541,
     542, 543, 544, 545, 546, 547, 548, 549, 550, 551, 552, 553, 554, 555, 556, 557, 558, 559, 560,
     561, 562, 563, 564, 565, 566, 567, 568, 569, 570, 571, 572, 573, 574, 575, 576, 577, 578, 579,
     580, 581, 582, 583, 584, 585, 586, 587, 588, 589, 590, 591, 592, 593, 594, 595, 596, 597, 598,
     599, 600, 601, 602, 603, 604, 605, 606, 607, 608, 609, 610, 611, 612, 613, 614, 615, 616, 617,
     618, 619, 620, 621, 622, 623, 624, 625, 626, 627, 628, 629, 630, 631, 632, 633, 634, 635, 636,
     637, 638, 639, 640, 641, 642, 643, 644, 645, 646, 647, 648, 649, 650, 651, 652, 653, 654, 655,
     656, 657, 658, 659, 660, 661, 662, 663, 664, 665, 666, 667, 668, 669, 670, 671, 672, 673, 674,
     675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685, 686, 687, 688, 689, 690, 691, 692, 693,
     694, 695, 696, 697, 698, 699, 700, 701, 702, 703, 704, 705, 706, 707, 708, 709, 710, 711, 712,
     713, 714, 715, 716, 717, 718, 719, 720, 721, 722, 723, 724, 725, 726, 727, 728, 729, 730, 731,
     732, 733, 734, 735, 736, 737, 738, 739, 740, 741, 742, 743, 744, 745, 746, 747, 748, 749, 750,
     751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764, 765, 766, 767, 768, 769,
     770, 771, 772, 773, 774, 775, 776, 777, 778, 779, 780, 781, 782, 783, 784, 785, 786, 787, 788,
     789, 790, 791, 792, 793, 794, 795, 796, 797, 798, 799, 800, 801, 802, 803, 804, 805, 806, 807,
     808, 809, 810, 811, 812, 813, 814, 815, 816, 817, 818, 819, 820, 821, 822, 823, 824, 825, 826,
     827, 828, 829, 830, 831, 832, 833, 834, 835, 836, 837, 838, 839, 840, 841, 842, 843, 844, 845,
     846, 847, 848, 850, 854, 858, 862, 866, 870, 874, 878, 882, 886, 890, 894, 898, 902, 906, 910,
     914, 918, 922, 926, 930, 934, 938, 942, 946, 950, 954, 958, 962, 966, 970, 974, 978, 982, 986,
     990, 994, 998, 1002, 1006, 1010, 1014, 1018, 1022, 1026, 1030, 1034, 1038, 1042, 1046, 1050,
     1054, 1058, 1062, 1066, 1070, 1074, 1078, 1082, 1086, 1090, 1094, 1098, 1102, 1106, 1110, 1114,
     1118, 1122, 1126, 1130, 1134, 1138, 1142, 1146, 1150, 1154, 1158, 1162, 1166, 1170, 1174, 1178,
     1182, 1186, 1190, 1194, 1198, 1202, 1206, 1210, 1214, 1218, 1222, 1226, 1230, 1234, 1238, 1242,
     1246, 1250, 1254, 1258, 1262, 1266, 1270, 1274, 1278, 1282, 1286, 1290, 1294, 1298, 1302, 1306,
     1310, 1314, 1318, 1322, 1326, 1330, 1334, 1338, 1342, 1346, 1350, 1354, 1358, 1362, 1366, 1370,
     1374, 1378, 1382, 1386, 1390, 1394, 1398, 1402, 1406, 1410, 1414, 1418, 1422, 1426, 1430, 1434,
     1438, 1442, 1446, 1450, 1454, 1458, 1462, 1466, 1470, 1474, 1478, 1482, 1486, 1490, 1494, 1498,
     1502, 1506, 1510, 1514, 1518, 1522, 1526, 1530, 1534, 1538, 1542, 1546, 1550, 1554, 1558, 1562,
     1566, 1570, 1574, 1578, 1582, 1586, 1590, 1594, 1598, 1602, 1606, 1610, 1614, 1618, 1622, 1626,
     1630, 1634, 1638, 1642, 1646, 1650, 1654, 1658, 1662, 1666, 1670, 1674, 1678, 1682, 1686, 1690,
     1694, 1698, 1702, 1706, 1710, 1714, 1718, 1722, 1726, 1730, 1734, 1738, 1742, 1746, 1750, 1754,
     1758, 1762, 1766, 1770, 1774, 1778, 1782, 1786, 1790, 1794, 1798, 1802, 1806, 1810, 1814, 1818,
     1822, 1826, 1830, 1834, 1838, 1842, 1846, 1850, 1854, 1858, 1862, 1866, 1870, 1874, 1878, 1882,
     1886, 1890, 1894, 1898, 1902, 1906, 1910, 1914, 1918, 1922, 1926, 1930, 1934, 1938, 1942, 1946,
     1950, 1954, 1958, 1962, 1966, 1970, 1974, 1978, 1982, 1986, 1990, 1994, 1998, 2002, 2006, 2010,
     2014, 2018, 2022, 2026, 2030, 2034, 2038, 2042, 2046, 2050, 2054, 2058, 2062, 2066, 2070, 2074,
     2078, 2082, 2086, 2090, 2094, 2098, 2102, 2106, 2110, 2114, 2118, 2122, 2123]

/-- The cut function of the T shards of `m06656`. -/
def m06656CutT (k : ℕ) : ℕ :=
  List.getD m06656CutsT k 2123

set_option maxRecDepth 100000 in
/-- Bounds of the T shards of `m06656`, as bit patterns of doubles. -/
def m06656BitsT : List UInt64 :=
    [4432083921267972225, 4444522279912867376, 4454028467321028008, 4461840847435254970,
     4468900802424456791, 4475329163475708352, 4481233207188137690, 4486191344337975785,
     4490773349949547705, 4495008173039959716, 4498871770241753539, 4502025526055421395,
     4505095758018397072, 4508242440057603749, 4510519672110548421, 4513089381358806260,
     4515074457460004120, 4517349200479442767, 4518902527454429906, 4520781094777096758,
     4522311442055890942, 4523609160574379745, 4525096981306569242, 4526447764009419799,
     4527383821462901512, 4528413344533324860, 4529533198508644631, 4530680147302307991,
     4531323438616562902, 4532004029870335435, 4532718554050869467, 4533463422246166568,
     4534234906002142150, 4535029212264371836, 4535483687307135325, 4535898005428890734,
     4536318159506848264, 4536742408860752088, 4537169100153707428, 4537596679060986096,
     4538023698125487481, 4538448821484292070, 4538870827392261489, 4539288608386964712,
     4539664796947225719, 4539868024944723900, 4540067810479323888, 4540263813811906442,
     4540455742770281056, 4540643349514159680, 4540826427587426961, 4541004808787205255,
     4541178359849534406, 4541346979651880925, 4541510595994327243, 4541669162845799004,
     4541822657731818503, 4541971078914071385, 4542114443362333679, 4542252784155987796,
     4542386148700766268, 4542514596702144171, 4542638198407968286, 4542757033162184399,
     4542871187751283098, 4542980755322020127, 4543085834060241651, 4543186526165588409,
     4543282937018180980, 4543375174130860305, 4543463346710006220, 4543547564630537868,
     4543627938287468173, 4543704577669693922, 4543777592308736430, 4543847090609325372,
     4543913179736817267, 4543975965223301103, 4544035550791638614, 4544092038183392832,
     4544138775475076221, 4544164069192918473, 4544187959681575082, 4544210493203074638,
     4544231714705076683, 4544251667943195221, 4544270395320725607, 4544287938053366960,
     4544304335993496413, 4544319627836206909, 4544333850925551141, 4544347041486664466,
     4544359234434020156, 4544370463602503400, 4544380761574640006, 4544390159895076257,
     4544398688928430589, 4544406378038858196, 4544413255494655845, 4544419348600772544,
     4544424683651208763, 4544429286016745476, 4544433180145804175, 4544436389591180257,
     4544438937085918169, 4544440844480152931, 4544442132909554031, 4544442822648974331,
     4544442933318319661, 4539939065036542739, 4539938703054741930, 4539938206696777133,
     4539937578147186716, 4539936819540862899, 4539935932979328824, 4539934920544519905,
     4539933784283291098, 4539932526179125346, 4539931148181943979, 4539929652213607146,
     4539928040177054573, 4539926313928536545, 4539924475284700761, 4539922526024127238,
     4539920467900641004, 4539918302656077640, 4539916031981917241, 4539913657537146659,
     4539911180944946300, 4539908603811797948, 4539905927731931081, 4539903154248270945,
     4539900284878675021, 4539897321107791225, 4539894264405910520, 4539891116233223820,
     4539887878003092544, 4539884551104084744, 4539881136897824911, 4539877636728046059,
     4539874051934912516, 4539870383817693279, 4539866633651084475, 4539862802677806625,
     4539858892133169400, 4539854903249638992, 4539850837221082583, 4539846695215764273,
     4539842478380056691, 4539838187848243522, 4539833824744561927, 4539829390175688926,
     4539824885219636804, 4539820310930610739, 4539815668350006507, 4539810958509381468,
     4539806182435446381, 4539801341117548435, 4539796435534538690, 4539791466644658244,
     4539786435397250574, 4539781342735460338, 4539776189580373628, 4539770976836182489,
     4539765705389152407, 4539760376114169052, 4539754989881660746, 4539749547540226161,
     4539744049939889875, 4539738497893021342, 4539732892217887801, 4539727233709039648,
     4539721523157431753, 4539715761350094937, 4539709949046501668, 4539704087003550649,
     4539698175958537400, 4539692216653648963, 4539686209796960906, 4539680156112567271,
     4539674056303753780, 4539667911056212978, 4539661721056455801, 4539655486970897985,
     4539649209467666170, 4539642889192960774, 4539636526802417196, 4539630122922704020,
     4539618931992177521, 4539605962047370707, 4539592912846927336, 4539579785581533137,
     4539566581446546978, 4539553301627218614, 4539539947263355120, 4539526519517292774,
     4539513019490489860, 4539499448306654462, 4539485807046552509, 4539472096810217925,
     4539458318671327245, 4539444473675241852, 4539430562872564994, 4539416587274798449,
     4539402547913222733, 4539388445762338545, 4539374281844299741, 4539360057133037305,
     4539345772590249907, 4539331429171925336, 4539317027816362409, 4539302569452878625,
     4539288054982708295, 4539273485347663820, 4539258861434254792, 4539244184136991778,
     4539229454315893442, 4539214672854897369, 4539199840590127128, 4539184958378984763,
     4539170027056750522, 4539155047458910169, 4539140020407823056, 4539124946696561721,
     4539109827143960624, 4539094662524857587, 4539079453629158872, 4539064201222318402,
     4539048906074907858, 4539033568944649349, 4539018190587487293, 4539002771736009792,
     4538987313120017612, 4538971815468685020, 4538956279492729987, 4538940705903071667,
     4538925095394668972, 4538909448676458679, 4538893766421107192, 4538878049319958034,
     4538862298030457106, 4538846513225494588, 4538830695561293774, 4538814845695989554,
     4538798964257884292, 4538783051892449468, 4538767109229208124, 4538751136890439292,
     4538735135498458461, 4538719105662986353, 4538703047999855377, 4538686963089050038,
     4538670851541371587, 4538654713933953396, 4538638550842310582, 4538622362841581044,
     4538606150506671959, 4538589914399803348, 4538573655079776402, 4538557373108663909,
     4538541069022427156, 4538524743366116654, 4538508396666155225, 4538492029467495698,
     4538475642280969617, 4538459235630353444, 4538442810032299353, 4538426366000025807,
     4538409904032770763, 4538393424646300954, 4538376928311102766, 4538360415540749371,
     4538343886801055479, 4538327342579616417, 4538310783349053827, 4538294209589505319,
     4538277621765546567, 4538261020325331985, 4538244405740905144, 4538227778459090637,
     4538211138928434051, 4538194487587493242, 4538177824893450820, 4538161151254183698,
     4538144467128159621, 4538127772922217757, 4538111069074660705, 4538094355990328856,
     4538077634092621079, 4538060903785980103, 4538044165485913616, 4538027419585039481,
     4538010666479027215, 4537993906565271789, 4537977140242355148, 4537960367880944541,
     4537943589872127845, 4537926806593766123, 4537910018415244992, 4537893225711502701,
     4537876428853332818, 4537859628205403014, 4537842824111557058, 4537826016950596072,
     4537809207062445380, 4537792394803263664, 4537775580509532395, 4537758764534686316,
     4537741947207641371, 4537725128866285371, 4537708309834572660, 4537691490439731448,
     4537674671015350184, 4537657851876833999, 4537641033342740184, 4537624215720336638,
     4537607399324219631, 4537590584464353396, 4537573771433918871, 4537556960542535793,
     4537540152078958577, 4537523346341513275, 4537506543616749043, 4537489744192568099,
     4537472948354457158, 4537456156382095479, 4537439368546334964, 4537422585126200100,
     4537405806392555591, 4537389032612337909, 4537372264050699901, 4537355500963522781,
     4537338743608373991, 4537321992241536594, 4537305247107186736, 4537288508451603258,
     4537271776523594136, 4537255051559585353, 4537238333795767225, 4537221623468303741,
     4537204920803635214, 4537188226024807095, 4537171539359295989, 4537154861023479609,
     4537138191234441748, 4537121530205952538, 4537104878144146871, 4537088235254939151,
     4537071601743315077, 4537054977803563838, 4537038363632385372, 4537021759421814596,
     4537005165356673023, 4536988581620202078, 4536972008390996829, 4536955445844715433,
     4536938894152950980, 4536922353482786956, 4536905823994653696, 4536889305853599869,
     4536872799209338697, 4536856304209863138, 4536839821003588305, 4536823349729426115,
     4536806890520544522, 4536790443512207456, 4536774008828213560, 4536757586585922715,
     4536741176905247971, 4536724779890567309, 4536708395642375672, 4536692024262169026,
     4536675665840081546, 4536659320456159098, 4536642988191773434, 4536626669110003685,
     4536610363272952886, 4536594070732217707, 4536577791532719583, 4536561525707706753,
     4536545273279962229, 4536529034260693198, 4536512808654646691, 4536496596451206839,
     4536480397618962869, 4536464212124014627, 4536448039909088050, 4536431880901016090,
     4536415735019215963, 4536399602146280949, 4536383482152057550, 4536367374882069769,
     4536351280145068322, 4536335197743234098, 4536319127438052669, 4536303068949576035,
     4536287021970034647, 4536270986131572176, 4536254961012914511, 4536238946138881959,
     4536222940925895004, 4536206944716136890, 4536190956706930530, 4536174975935468654,
     4536159001245301857, 4536143031175170161, 4536127063864848327, 4536111096892470485,
     4536095126882907365, 4536079148838835242, 4536063154460651068, 4536047125848044823,
     4536030999551333208, 4536014909949434597, 4535998863188250606, 4535982859183145754,
     4535966897845805337, 4535950979087771548, 4535935102820603430, 4535919268955788030,
     4535903477405157566, 4535887728080146384, 4535872020892444515, 4535856355753747062,
     4535840732575512546, 4535825151269220179, 4535809611746250544, 4535794113918190777,
     4535778657696530140, 4535763242992717345, 4535747869718268208, 4535732537784744812,
     4535717247103684198, 4535701997586595191, 4535686789144997876, 4535671621690412798,
     4535656495134507867, 4535641409389049889, 4535626364365667854, 4535611359975905928,
     4535596396131589466, 4535581472744373548, 4535566589726106902, 4535551746988441211,
     4535536944443278956, 4535522182002546983, 4535507459578125673, 4535492777082078971,
     4535478134426339627, 4535463531522906277, 4535448968283878443, 4535434444621580718,
     4535419960448194872, 4535405515675975921, 4535391110217365746, 4535376743984795166,
     4535362416890656541, 4535348128847496719, 4535333879767852309, 4535319669564291344,
     4535305498149629419, 4535291365436736203, 4535277271338498258, 4535263215767713456,
     4535249198637341148, 4535235219860613258, 4535221279350779431, 4535207377020993876,
     4535193512784567460, 4535179686554833901, 4535165898245337326, 4535152147769779228,
     4535138435041670531, 4535124695187529613, 4535097420204061568, 4535070220198359898,
     4535043094998491422, 4535016044432722209, 4534989068329574119, 4534962166517805111,
     4534935338825790854, 4534908585082614977, 4534881905117450012, 4534855298759649589,
     4534828765838540917, 4534802306183835218, 4534775919625573914, 4534749605994072293,
     4534723365119446445, 4534697196832386531, 4534671100963632440, 4534645077344029524,
     4534619125804709963, 4534593246177071037, 4534567438292665460, 4534541701983502262,
     4534516037081403243, 4534490443418614345, 4534464920827721165, 4534439469141451810,
     4534414088192606625, 4534388777814299229, 4534363537839877075, 4534338368102864857,
     4534313268437246810, 4534288238677131791, 4534263278656752169, 4534238388210441007,
     4534213567172900931, 4534188815379246483, 4534164132664598391, 4534139518864177750,
     4534114973813836045, 4534090497349615453, 4534066089307712973, 4534041749524740742,
     4534017477837203731, 4533993274082073716, 4533969138096413764, 4533945069717903920,
     4533921068783877551, 4533897135132104340, 4533873268600751347, 4533849469028248495,
     4533825736253375292, 4533802070114823655, 4533778470451759534, 4533754937103639989,
     4533731469910022132, 4533708068710866487, 4533684733346449278, 4533661463657066871,
     4533638259483451373, 4533615120666484114, 4533592047047364595, 4533569038467411670,
     4533546094768368041, 4533523215792092247, 4533500401380825391, 4533477651377003262,
     4533454965623407370, 4533432343963271544, 4533409786239820231, 4533387292296502753,
     4533364861976979552, 4533342495125566544, 4533320191586323004, 4533297951203794981,
     4533275773822932085, 4533253659288897200, 4533231607446933953, 4533209618142692118,
     4533187691222118941, 4533165826531351214, 4533144023916912055, 4533122283225351201,
     4533100604303806909, 4533078986999560739, 4533057431160163064, 4533035936633464032,
     4533014503267572137, 4532993130910647039, 4532971819411234181, 4532950568618207845,
     4532929378380906083, 4532908248548743696, 4532887178971297539, 4532866169498534053,
     4532845219980755505, 4532824330268403603, 4532803500212260989, 4532782729663539997,
     4532762018473209159, 4532741366493050353, 4532720773575013901, 4532700239571394249,
     4532679764334433369, 4532659347716991646, 4532638989571969123, 4532618689752497158,
     4532598448112182385, 4532578264504762826, 4532558138784168180, 4532538070804722751,
     4532518060421013550, 4532498107488077546, 4532478211861028734, 4532458373395462244,
     4532438591947096869, 4532418867371757482, 4532399199525802156, 4532379588265643678,
     4532360033448284182, 4532340534930811740, 4532321092570428560, 4532301706224715709,
     4532282375751625283, 4532263101009392858, 4532243881856491880, 4532224718151695967,
     4532205609754094886, 4532186556522827860, 4532167558317427748, 4532148614997858369,
     4532129726424183420, 4532110892456899826, 4532092112956586067, 4532073387784244515,
     4532054716800940667, 4532036099868286930, 4532017536848106272, 4531999027602455847,
     4531980571993618943, 4531962169883978141, 4531943821136491162, 4531925525614337320,
     4531907283180880759, 4531889093699765519, 4531870957034879346, 4531852873050549273,
     4531834841611379721, 4531816862582122778, 4531798935827847977, 4531781061213833707,
     4531763238605771811, 4531745467869459145, 4531727748870887628, 4531710081476705587,
     4531692465553457485, 4531674900968200548, 4531657387588160572, 4531639925280854674,
     4531622513914011308, 4531605153355669860, 4531587843474151844, 4531570584138162663,
     4531553375216615137, 4531536216578498156, 4531519108093259782, 4531502049630516338,
     4531485041060191313, 4531468082252558157, 4531451173078095101, 4531434313407701523,
     4531417503112311667, 4531400742063219995, 4531384030131879098, 4531367367190319247,
     4531350753110483797, 4531334187764731479, 4531317671025777757, 4531301202766448850,
     4531284782860013274, 4531268411179771851, 4531252087599509608, 4531235811993386312,
     4531219584235421373, 4531203404200213363, 4531187271762485019, 4531171186797331131,
     4531155149180039246, 4531139158786178099, 4531123215491621276, 4531107319172423971,
     4531091469705028655, 4531075666965963107, 4531059910832151824, 4531044201180786253,
     4531028537889177234, 4531012920835114466, 4530997349896533971, 4530981824951616572,
     4530966345878811980, 4530950912556981188, 4530935524865113848, 4530920182682402423,
     4530904885888499856, 4530889634363137876, 4530874427986360838, 4530859266638467282,
     4530844150200064545, 4530829078551980310, 4530814051575237091, 4530799069151244481,
     4530784131161525818, 4530769237487989767, 4530754388012697797, 4530739582618134618,
     4530724821186860010, 4530710103601790349, 4530695429746051322, 4535165985924015586,
     4539601779562518810, 4539487381735684561, 4539374341221682314, 4539262643535129997,
     4539152274317623185, 4539043219337777007, 4538935464490591546, 4538828995800809186,
     4538723799417392305, 4538619861610633022, 4538517168777335181, 4538415707441914620,
     4538315464248179172, 4538216425962072240, 4538118579472922479, 4538021911790072514,
     4537926410042081185, 4537832061477333993, 4537738853464106364, 4537646773485700958,
     4537555809144960215, 4537465948158481383, 4537377178361349794, 4537289487702038575,
     4537202864242035468, 4537117296159153560, 4537032771740297343, 4536949279383714697,
     4536866807600629360, 4536785345013111323, 4536704880351413027, 4536625402453755157,
     4536546900266624626, 4536469362844042110, 4536392779345673267, 4536317139037368814,
     4536242431290398921, 4536168645578220278, 4536095771478092254, 4536023798670607652,
     4535952716938136994, 4535882516163091855, 4535813186327516941, 4535744717513862763,
     4535677099901926702, 4535610323772484123, 4535544379501404494, 4535479257560000935,
     4535414948516937811, 4535351443035524495, 4535288731872926102, 4535226805879447860,
     4535165655997423562, 4535085721764079199, 4534966472845971733, 4534848722911791712,
     4534732454572930035, 4534617650620486357, 4534504294022136186, 4534392367921385807,
     4534281855634706444, 4534172740652202235, 4534065006634544552, 4533958637409451191,
     4533853616975815285, 4533749929497055740, 4533647559302112682, 4533546490885264899,
     4533446708899415484, 4533348198161942441, 4533250943650836724, 4533154930500085190,
     4533060144001952307, 4532966569602361638, 4532874192903296732, 4532782999658871750,
     4532692975774951113, 4532604107306938195, 4532516380459281955, 4532429781585208563,
     4532344297184121649, 4532259913899438720, 4532176618518921269, 4532094397971925681,
     4532013239330490505, 4531933129805374176, 4531854056745150489, 4531776007637017523,
     4531698970105069618, 4531622931907755781, 4531547880936571958, 4531473805215346419,
     4531400692899648300, 4531328532274952216, 4531257311754917323, 4531187019880817490,
     4531117645320986493, 4531049176868930509, 4530981603441483230, 4530914914079257123,
     4530849097944374189, 4530784144320093082, 4530720042608033257, 4530656782327926508,
     4530567481100676622, 4530444264327955030, 4530322668940161211, 4530202674900179380,
     4530084262400755187, 4529967411855688767, 4529852103898983999, 4529738319383961835,
     4529626039382021083, 4529515245179211654, 4529405918274586319, 4529298040375422157,
     4529191593399743919, 4529086559471127348, 4528982920916849362, 4528880660269276957,
     4528779760259484171, 4528680203816231521, 4528581974066412337, 4528485054331046474,
     4528389428122617510, 4528295079143817961, 4528201991287068584, 4528110148631652665,
     4528019535441852447, 4527930136163737309, 4527841935425633252, 4527754918034846716,
     4527669068975353635, 4527584373407881363, 4527500816666495649, 4527418384256657813,
     4527337061855010449, 4527256835306069005, 4527177690620413812, 4527099613975687134,
     4527022591711837760, 4526946610329900490, 4526871656490780394, 4526797717013909570,
     4526724778875926777, 4526652829208061582, 4526581855294058716, 4526511844570130828,
     4526442784622860791, 4526374663185728871, 4526307468140480767, 4526241187514281354,
     4526175809477404387, 4526105019176685567, 4525977803615944366, 4525852323950755058,
     4525728557641239690, 4525606482420711891, 4525486076291542807, 4525367317522853296,
     4525250184646799251, 4525134656456836461, 4525020712004812989, 4524908330596564720,
     4524797491790517235, 4524688175395868706, 4524580361466728058, 4524474030303427876,
     4524369162447044354, 4524265738676865400, 4524163740008571843, 4524063147691378770,
     4523963943205018359, 4523866108258314923, 4523769624785109523, 4523674474942818744,
     4523580641109627158, 4523488105882578573, 4523396852073694851, 4523306862708302647,
     4523218121023658240, 4523130610465271120, 4523044314684781942, 4522959217537691062,
     4522875303081603943, 4522792555573137978, 4522710959465912231, 4522630499408716392,
     4522551160242327015, 4522472926998257184, 4522395784896558088, 4522319719342727490,
     4522244715926716426, 4522170760420048910, 4522097838774157649, 4522025937117553820,
     4521955041754429316, 4521885139163055445, 4521816215992885176, 4521748259062974401,
     4521681255359821710, 4521615192035348341, 4521486086930328294, 4521357646013210240,
     4521231010714147998, 4521106156623247350, 4520983059643356201, 4520861695985598351,
     4520742042166406270, 4520624075003138590, 4520507771610952247, 4520393109399657733,
     4520280066068888506, 4520168619605412645, 4520058748280932022, 4519950430647444613,
     4519843645533609513, 4519738372042217489, 4519634589545681162, 4519532277684301719,
     4519431416363630397, 4519331985748904686, 4519233966263040926, 4519137338583774803,
     4519042083640520606, 4518948182611121216, 4518855616919038010, 4518764368230405659,
     4518674418450816914, 4518585749722516880, 4518498344421724302, 4518412185155548903,
     4518327254759124121, 4518243536292832458, 4518161013039896510, 4518079668503504047,
     4517999486403844819, 4517920450675687400, 4517842545465859322, 4517765755130297361,
     4517690064231511852, 4517615457535772164, 4517541920011674927, 4517469436826821794,
     4517397993345349925, 4517327575125567244, 4517258167917578196, 4517189757660779521,
     4517122330481623737, 4517001319130657873, 4516870315316309105, 4516741196615148680,
     4516613936730489514, 4516488509716834060, 4516364889975814647, 4516243052251475980,
     4516122971625627949, 4516004623514567087, 4515887983664654686, 4515773028147295899,
     4515659733355615304, 4515548076000137793, 4515438033104360817, 4515329582001444215,
     4515222700330415549, 4515117366031697302, 4515013557343376878, 4514911252797609787,
     4514810431216720492, 4514711071709720575, 4514613153668005358, 4514516656762745416,
     4514421560940916177, 4514327846421417471, 4514235493691464876, 4514144483503929233,
     4514054796873487480, 4513966415073024449, 4513879319630059019, 4513793492324814365,
     4513708915185658861, 4513625570486214946, 4513543440742361078, 4513462508708918342,
     4513382757376887214, 4513304169969888077, 4513226729941325827, 4513150420971359755,
     4513075226964397347, 4513001132045824480, 4512928120559031278, 4512856177062579734,
     4512785286327246147, 4512715433333902299, 4512646603269994807, 4512550736429505415,
     4512417080773646532, 4512285384531547602, 4512155619679978085, 4512027758583161677,
     4511901773987525978, 4511777639016607761, 4511655327166727026, 4511534812301230993,
     4511416068645452619, 4511299070782800610, 4511183793649894467, 4511070212531351497,
     4510958303055404325, 4510848041189371702, 4510739403235153966, 4510632365824657696,
     4510526905915710370, 4510423000787501816, 4510320628036168111, 4510219765570806867,
     4510120391609231769, 4510022484673647741, 4500954716501709667]

/-- The bounds of the T shards of `m06656` as doubles. -/
def m06656BT (k : ℕ) : Float :=
  Float.ofBits (List.getD m06656BitsT k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The cuts of the T shards of `m06656` are monotone. -/
theorem m06656CutT_mono : Monotone m06656CutT :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

/-- The check of shard `k` of the T shards of `m06656`. -/
def m06656PT (k : ℕ) : Prop :=
  TSPCheck.T.rangeFast ⟨3/4000, 1001/1000, 11/2, 100049/100000, 9, 8, 1/800⟩ (m06656CutT k)
    (m06656CutT (k + 1)) (m06656BT k) = true

set_option maxRecDepth 100000 in
/-- The T shards 0 to 63 of `m06656` pass. -/
theorem m06656_hT_0 : ∀ k < 64, m06656PT k := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0000
  · exact TSPShards.Lower.TFf.s0001
  · exact TSPShards.Lower.TFf.s0002
  · exact TSPShards.Lower.TFf.s0003
  · exact TSPShards.Lower.TFf.s0004
  · exact TSPShards.Lower.TFf.s0005
  · exact TSPShards.Lower.TFf.s0006
  · exact TSPShards.Lower.TFf.s0007
  · exact TSPShards.Lower.TFf.s0008
  · exact TSPShards.Lower.TFf.s0009
  · exact TSPShards.Lower.TFf.s0010
  · exact TSPShards.Lower.TFf.s0011
  · exact TSPShards.Lower.TFf.s0012
  · exact TSPShards.Lower.TFf.s0013
  · exact TSPShards.Lower.TFf.s0014
  · exact TSPShards.Lower.TFf.s0015
  · exact TSPShards.Lower.TFf.s0016
  · exact TSPShards.Lower.TFf.s0017
  · exact TSPShards.Lower.TFf.s0018
  · exact TSPShards.Lower.TFf.s0019
  · exact TSPShards.Lower.TFf.s0020
  · exact TSPShards.Lower.TFf.s0021
  · exact TSPShards.Lower.TFf.s0022
  · exact TSPShards.Lower.TFf.s0023
  · exact TSPShards.Lower.TFf.s0024
  · exact TSPShards.Lower.TFf.s0025
  · exact TSPShards.Lower.TFf.s0026
  · exact TSPShards.Lower.TFf.s0027
  · exact TSPShards.Lower.TFf.s0028
  · exact TSPShards.Lower.TFf.s0029
  · exact TSPShards.Lower.TFf.s0030
  · exact TSPShards.Lower.TFf.s0031
  · exact TSPShards.Lower.TFf.s0032
  · exact TSPShards.Lower.TFf.s0033
  · exact TSPShards.Lower.TFf.s0034
  · exact TSPShards.Lower.TFf.s0035
  · exact TSPShards.Lower.TFf.s0036
  · exact TSPShards.Lower.TFf.s0037
  · exact TSPShards.Lower.TFf.s0038
  · exact TSPShards.Lower.TFf.s0039
  · exact TSPShards.Lower.TFf.s0040
  · exact TSPShards.Lower.TFf.s0041
  · exact TSPShards.Lower.TFf.s0042
  · exact TSPShards.Lower.TFf.s0043
  · exact TSPShards.Lower.TFf.s0044
  · exact TSPShards.Lower.TFf.s0045
  · exact TSPShards.Lower.TFf.s0046
  · exact TSPShards.Lower.TFf.s0047
  · exact TSPShards.Lower.TFf.s0048
  · exact TSPShards.Lower.TFf.s0049
  · exact TSPShards.Lower.TFf.s0050
  · exact TSPShards.Lower.TFf.s0051
  · exact TSPShards.Lower.TFf.s0052
  · exact TSPShards.Lower.TFf.s0053
  · exact TSPShards.Lower.TFf.s0054
  · exact TSPShards.Lower.TFf.s0055
  · exact TSPShards.Lower.TFf.s0056
  · exact TSPShards.Lower.TFf.s0057
  · exact TSPShards.Lower.TFf.s0058
  · exact TSPShards.Lower.TFf.s0059
  · exact TSPShards.Lower.TFf.s0060
  · exact TSPShards.Lower.TFf.s0061
  · exact TSPShards.Lower.TFf.s0062
  · exact TSPShards.Lower.TFf.s0063

set_option maxRecDepth 100000 in
/-- The T shards 64 to 127 of `m06656` pass. -/
theorem m06656_hT_1 : ∀ k < 64, m06656PT (64 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0064
  · exact TSPShards.Lower.TFf.s0065
  · exact TSPShards.Lower.TFf.s0066
  · exact TSPShards.Lower.TFf.s0067
  · exact TSPShards.Lower.TFf.s0068
  · exact TSPShards.Lower.TFf.s0069
  · exact TSPShards.Lower.TFf.s0070
  · exact TSPShards.Lower.TFf.s0071
  · exact TSPShards.Lower.TFf.s0072
  · exact TSPShards.Lower.TFf.s0073
  · exact TSPShards.Lower.TFf.s0074
  · exact TSPShards.Lower.TFf.s0075
  · exact TSPShards.Lower.TFf.s0076
  · exact TSPShards.Lower.TFf.s0077
  · exact TSPShards.Lower.TFf.s0078
  · exact TSPShards.Lower.TFf.s0079
  · exact TSPShards.Lower.TFf.s0080
  · exact TSPShards.Lower.TFf.s0081
  · exact TSPShards.Lower.TFf.s0082
  · exact TSPShards.Lower.TFf.s0083
  · exact TSPShards.Lower.TFf.s0084
  · exact TSPShards.Lower.TFf.s0085
  · exact TSPShards.Lower.TFf.s0086
  · exact TSPShards.Lower.TFf.s0087
  · exact TSPShards.Lower.TFf.s0088
  · exact TSPShards.Lower.TFf.s0089
  · exact TSPShards.Lower.TFf.s0090
  · exact TSPShards.Lower.TFf.s0091
  · exact TSPShards.Lower.TFf.s0092
  · exact TSPShards.Lower.TFf.s0093
  · exact TSPShards.Lower.TFf.s0094
  · exact TSPShards.Lower.TFf.s0095
  · exact TSPShards.Lower.TFf.s0096
  · exact TSPShards.Lower.TFf.s0097
  · exact TSPShards.Lower.TFf.s0098
  · exact TSPShards.Lower.TFf.s0099
  · exact TSPShards.Lower.TFf.s0100
  · exact TSPShards.Lower.TFf.s0101
  · exact TSPShards.Lower.TFf.s0102
  · exact TSPShards.Lower.TFf.s0103
  · exact TSPShards.Lower.TFf.s0104
  · exact TSPShards.Lower.TFf.s0105
  · exact TSPShards.Lower.TFf.s0106
  · exact TSPShards.Lower.TFf.s0107
  · exact TSPShards.Lower.TFf.s0108
  · exact TSPShards.Lower.TFf.s0109
  · exact TSPShards.Lower.TFf.s0110
  · exact TSPShards.Lower.TFf.s0111
  · exact TSPShards.Lower.TFf.s0112
  · exact TSPShards.Lower.TFf.s0113
  · exact TSPShards.Lower.TFf.s0114
  · exact TSPShards.Lower.TFf.s0115
  · exact TSPShards.Lower.TFf.s0116
  · exact TSPShards.Lower.TFf.s0117
  · exact TSPShards.Lower.TFf.s0118
  · exact TSPShards.Lower.TFf.s0119
  · exact TSPShards.Lower.TFf.s0120
  · exact TSPShards.Lower.TFf.s0121
  · exact TSPShards.Lower.TFf.s0122
  · exact TSPShards.Lower.TFf.s0123
  · exact TSPShards.Lower.TFf.s0124
  · exact TSPShards.Lower.TFf.s0125
  · exact TSPShards.Lower.TFf.s0126
  · exact TSPShards.Lower.TFf.s0127

set_option maxRecDepth 100000 in
/-- The T shards 128 to 191 of `m06656` pass. -/
theorem m06656_hT_2 : ∀ k < 64, m06656PT (128 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0128
  · exact TSPShards.Lower.TFf.s0129
  · exact TSPShards.Lower.TFf.s0130
  · exact TSPShards.Lower.TFf.s0131
  · exact TSPShards.Lower.TFf.s0132
  · exact TSPShards.Lower.TFf.s0133
  · exact TSPShards.Lower.TFf.s0134
  · exact TSPShards.Lower.TFf.s0135
  · exact TSPShards.Lower.TFf.s0136
  · exact TSPShards.Lower.TFf.s0137
  · exact TSPShards.Lower.TFf.s0138
  · exact TSPShards.Lower.TFf.s0139
  · exact TSPShards.Lower.TFf.s0140
  · exact TSPShards.Lower.TFf.s0141
  · exact TSPShards.Lower.TFf.s0142
  · exact TSPShards.Lower.TFf.s0143
  · exact TSPShards.Lower.TFf.s0144
  · exact TSPShards.Lower.TFf.s0145
  · exact TSPShards.Lower.TFf.s0146
  · exact TSPShards.Lower.TFf.s0147
  · exact TSPShards.Lower.TFf.s0148
  · exact TSPShards.Lower.TFf.s0149
  · exact TSPShards.Lower.TFf.s0150
  · exact TSPShards.Lower.TFf.s0151
  · exact TSPShards.Lower.TFf.s0152
  · exact TSPShards.Lower.TFf.s0153
  · exact TSPShards.Lower.TFf.s0154
  · exact TSPShards.Lower.TFf.s0155
  · exact TSPShards.Lower.TFf.s0156
  · exact TSPShards.Lower.TFf.s0157
  · exact TSPShards.Lower.TFf.s0158
  · exact TSPShards.Lower.TFf.s0159
  · exact TSPShards.Lower.TFf.s0160
  · exact TSPShards.Lower.TFf.s0161
  · exact TSPShards.Lower.TFf.s0162
  · exact TSPShards.Lower.TFf.s0163
  · exact TSPShards.Lower.TFf.s0164
  · exact TSPShards.Lower.TFf.s0165
  · exact TSPShards.Lower.TFf.s0166
  · exact TSPShards.Lower.TFf.s0167
  · exact TSPShards.Lower.TFf.s0168
  · exact TSPShards.Lower.TFf.s0169
  · exact TSPShards.Lower.TFf.s0170
  · exact TSPShards.Lower.TFf.s0171
  · exact TSPShards.Lower.TFf.s0172
  · exact TSPShards.Lower.TFf.s0173
  · exact TSPShards.Lower.TFf.s0174
  · exact TSPShards.Lower.TFf.s0175
  · exact TSPShards.Lower.TFf.s0176
  · exact TSPShards.Lower.TFf.s0177
  · exact TSPShards.Lower.TFf.s0178
  · exact TSPShards.Lower.TFf.s0179
  · exact TSPShards.Lower.TFf.s0180
  · exact TSPShards.Lower.TFf.s0181
  · exact TSPShards.Lower.TFf.s0182
  · exact TSPShards.Lower.TFf.s0183
  · exact TSPShards.Lower.TFf.s0184
  · exact TSPShards.Lower.TFf.s0185
  · exact TSPShards.Lower.TFf.s0186
  · exact TSPShards.Lower.TFf.s0187
  · exact TSPShards.Lower.TFf.s0188
  · exact TSPShards.Lower.TFf.s0189
  · exact TSPShards.Lower.TFf.s0190
  · exact TSPShards.Lower.TFf.s0191

set_option maxRecDepth 100000 in
/-- The T shards 192 to 255 of `m06656` pass. -/
theorem m06656_hT_3 : ∀ k < 64, m06656PT (192 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0192
  · exact TSPShards.Lower.TFf.s0193
  · exact TSPShards.Lower.TFf.s0194
  · exact TSPShards.Lower.TFf.s0195
  · exact TSPShards.Lower.TFf.s0196
  · exact TSPShards.Lower.TFf.s0197
  · exact TSPShards.Lower.TFf.s0198
  · exact TSPShards.Lower.TFf.s0199
  · exact TSPShards.Lower.TFf.s0200
  · exact TSPShards.Lower.TFf.s0201
  · exact TSPShards.Lower.TFf.s0202
  · exact TSPShards.Lower.TFf.s0203
  · exact TSPShards.Lower.TFf.s0204
  · exact TSPShards.Lower.TFf.s0205
  · exact TSPShards.Lower.TFf.s0206
  · exact TSPShards.Lower.TFf.s0207
  · exact TSPShards.Lower.TFf.s0208
  · exact TSPShards.Lower.TFf.s0209
  · exact TSPShards.Lower.TFf.s0210
  · exact TSPShards.Lower.TFf.s0211
  · exact TSPShards.Lower.TFf.s0212
  · exact TSPShards.Lower.TFf.s0213
  · exact TSPShards.Lower.TFf.s0214
  · exact TSPShards.Lower.TFf.s0215
  · exact TSPShards.Lower.TFf.s0216
  · exact TSPShards.Lower.TFf.s0217
  · exact TSPShards.Lower.TFf.s0218
  · exact TSPShards.Lower.TFf.s0219
  · exact TSPShards.Lower.TFf.s0220
  · exact TSPShards.Lower.TFf.s0221
  · exact TSPShards.Lower.TFf.s0222
  · exact TSPShards.Lower.TFf.s0223
  · exact TSPShards.Lower.TFf.s0224
  · exact TSPShards.Lower.TFf.s0225
  · exact TSPShards.Lower.TFf.s0226
  · exact TSPShards.Lower.TFf.s0227
  · exact TSPShards.Lower.TFf.s0228
  · exact TSPShards.Lower.TFf.s0229
  · exact TSPShards.Lower.TFf.s0230
  · exact TSPShards.Lower.TFf.s0231
  · exact TSPShards.Lower.TFf.s0232
  · exact TSPShards.Lower.TFf.s0233
  · exact TSPShards.Lower.TFf.s0234
  · exact TSPShards.Lower.TFf.s0235
  · exact TSPShards.Lower.TFf.s0236
  · exact TSPShards.Lower.TFf.s0237
  · exact TSPShards.Lower.TFf.s0238
  · exact TSPShards.Lower.TFf.s0239
  · exact TSPShards.Lower.TFf.s0240
  · exact TSPShards.Lower.TFf.s0241
  · exact TSPShards.Lower.TFf.s0242
  · exact TSPShards.Lower.TFf.s0243
  · exact TSPShards.Lower.TFf.s0244
  · exact TSPShards.Lower.TFf.s0245
  · exact TSPShards.Lower.TFf.s0246
  · exact TSPShards.Lower.TFf.s0247
  · exact TSPShards.Lower.TFf.s0248
  · exact TSPShards.Lower.TFf.s0249
  · exact TSPShards.Lower.TFf.s0250
  · exact TSPShards.Lower.TFf.s0251
  · exact TSPShards.Lower.TFf.s0252
  · exact TSPShards.Lower.TFf.s0253
  · exact TSPShards.Lower.TFf.s0254
  · exact TSPShards.Lower.TFf.s0255

set_option maxRecDepth 100000 in
/-- The T shards 256 to 319 of `m06656` pass. -/
theorem m06656_hT_4 : ∀ k < 64, m06656PT (256 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0256
  · exact TSPShards.Lower.TFf.s0257
  · exact TSPShards.Lower.TFf.s0258
  · exact TSPShards.Lower.TFf.s0259
  · exact TSPShards.Lower.TFf.s0260
  · exact TSPShards.Lower.TFf.s0261
  · exact TSPShards.Lower.TFf.s0262
  · exact TSPShards.Lower.TFf.s0263
  · exact TSPShards.Lower.TFf.s0264
  · exact TSPShards.Lower.TFf.s0265
  · exact TSPShards.Lower.TFf.s0266
  · exact TSPShards.Lower.TFf.s0267
  · exact TSPShards.Lower.TFf.s0268
  · exact TSPShards.Lower.TFf.s0269
  · exact TSPShards.Lower.TFf.s0270
  · exact TSPShards.Lower.TFf.s0271
  · exact TSPShards.Lower.TFf.s0272
  · exact TSPShards.Lower.TFf.s0273
  · exact TSPShards.Lower.TFf.s0274
  · exact TSPShards.Lower.TFf.s0275
  · exact TSPShards.Lower.TFf.s0276
  · exact TSPShards.Lower.TFf.s0277
  · exact TSPShards.Lower.TFf.s0278
  · exact TSPShards.Lower.TFf.s0279
  · exact TSPShards.Lower.TFf.s0280
  · exact TSPShards.Lower.TFf.s0281
  · exact TSPShards.Lower.TFf.s0282
  · exact TSPShards.Lower.TFf.s0283
  · exact TSPShards.Lower.TFf.s0284
  · exact TSPShards.Lower.TFf.s0285
  · exact TSPShards.Lower.TFf.s0286
  · exact TSPShards.Lower.TFf.s0287
  · exact TSPShards.Lower.TFf.s0288
  · exact TSPShards.Lower.TFf.s0289
  · exact TSPShards.Lower.TFf.s0290
  · exact TSPShards.Lower.TFf.s0291
  · exact TSPShards.Lower.TFf.s0292
  · exact TSPShards.Lower.TFf.s0293
  · exact TSPShards.Lower.TFf.s0294
  · exact TSPShards.Lower.TFf.s0295
  · exact TSPShards.Lower.TFf.s0296
  · exact TSPShards.Lower.TFf.s0297
  · exact TSPShards.Lower.TFf.s0298
  · exact TSPShards.Lower.TFf.s0299
  · exact TSPShards.Lower.TFf.s0300
  · exact TSPShards.Lower.TFf.s0301
  · exact TSPShards.Lower.TFf.s0302
  · exact TSPShards.Lower.TFf.s0303
  · exact TSPShards.Lower.TFf.s0304
  · exact TSPShards.Lower.TFf.s0305
  · exact TSPShards.Lower.TFf.s0306
  · exact TSPShards.Lower.TFf.s0307
  · exact TSPShards.Lower.TFf.s0308
  · exact TSPShards.Lower.TFf.s0309
  · exact TSPShards.Lower.TFf.s0310
  · exact TSPShards.Lower.TFf.s0311
  · exact TSPShards.Lower.TFf.s0312
  · exact TSPShards.Lower.TFf.s0313
  · exact TSPShards.Lower.TFf.s0314
  · exact TSPShards.Lower.TFf.s0315
  · exact TSPShards.Lower.TFf.s0316
  · exact TSPShards.Lower.TFf.s0317
  · exact TSPShards.Lower.TFf.s0318
  · exact TSPShards.Lower.TFf.s0319

set_option maxRecDepth 100000 in
/-- The T shards 320 to 383 of `m06656` pass. -/
theorem m06656_hT_5 : ∀ k < 64, m06656PT (320 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0320
  · exact TSPShards.Lower.TFf.s0321
  · exact TSPShards.Lower.TFf.s0322
  · exact TSPShards.Lower.TFf.s0323
  · exact TSPShards.Lower.TFf.s0324
  · exact TSPShards.Lower.TFf.s0325
  · exact TSPShards.Lower.TFf.s0326
  · exact TSPShards.Lower.TFf.s0327
  · exact TSPShards.Lower.TFf.s0328
  · exact TSPShards.Lower.TFf.s0329
  · exact TSPShards.Lower.TFf.s0330
  · exact TSPShards.Lower.TFf.s0331
  · exact TSPShards.Lower.TFf.s0332
  · exact TSPShards.Lower.TFf.s0333
  · exact TSPShards.Lower.TFf.s0334
  · exact TSPShards.Lower.TFf.s0335
  · exact TSPShards.Lower.TFf.s0336
  · exact TSPShards.Lower.TFf.s0337
  · exact TSPShards.Lower.TFf.s0338
  · exact TSPShards.Lower.TFf.s0339
  · exact TSPShards.Lower.TFf.s0340
  · exact TSPShards.Lower.TFf.s0341
  · exact TSPShards.Lower.TFf.s0342
  · exact TSPShards.Lower.TFf.s0343
  · exact TSPShards.Lower.TFf.s0344
  · exact TSPShards.Lower.TFf.s0345
  · exact TSPShards.Lower.TFf.s0346
  · exact TSPShards.Lower.TFf.s0347
  · exact TSPShards.Lower.TFf.s0348
  · exact TSPShards.Lower.TFf.s0349
  · exact TSPShards.Lower.TFf.s0350
  · exact TSPShards.Lower.TFf.s0351
  · exact TSPShards.Lower.TFf.s0352
  · exact TSPShards.Lower.TFf.s0353
  · exact TSPShards.Lower.TFf.s0354
  · exact TSPShards.Lower.TFf.s0355
  · exact TSPShards.Lower.TFf.s0356
  · exact TSPShards.Lower.TFf.s0357
  · exact TSPShards.Lower.TFf.s0358
  · exact TSPShards.Lower.TFf.s0359
  · exact TSPShards.Lower.TFf.s0360
  · exact TSPShards.Lower.TFf.s0361
  · exact TSPShards.Lower.TFf.s0362
  · exact TSPShards.Lower.TFf.s0363
  · exact TSPShards.Lower.TFf.s0364
  · exact TSPShards.Lower.TFf.s0365
  · exact TSPShards.Lower.TFf.s0366
  · exact TSPShards.Lower.TFf.s0367
  · exact TSPShards.Lower.TFf.s0368
  · exact TSPShards.Lower.TFf.s0369
  · exact TSPShards.Lower.TFf.s0370
  · exact TSPShards.Lower.TFf.s0371
  · exact TSPShards.Lower.TFf.s0372
  · exact TSPShards.Lower.TFf.s0373
  · exact TSPShards.Lower.TFf.s0374
  · exact TSPShards.Lower.TFf.s0375
  · exact TSPShards.Lower.TFf.s0376
  · exact TSPShards.Lower.TFf.s0377
  · exact TSPShards.Lower.TFf.s0378
  · exact TSPShards.Lower.TFf.s0379
  · exact TSPShards.Lower.TFf.s0380
  · exact TSPShards.Lower.TFf.s0381
  · exact TSPShards.Lower.TFf.s0382
  · exact TSPShards.Lower.TFf.s0383

set_option maxRecDepth 100000 in
/-- The T shards 384 to 447 of `m06656` pass. -/
theorem m06656_hT_6 : ∀ k < 64, m06656PT (384 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0384
  · exact TSPShards.Lower.TFf.s0385
  · exact TSPShards.Lower.TFf.s0386
  · exact TSPShards.Lower.TFf.s0387
  · exact TSPShards.Lower.TFf.s0388
  · exact TSPShards.Lower.TFf.s0389
  · exact TSPShards.Lower.TFf.s0390
  · exact TSPShards.Lower.TFf.s0391
  · exact TSPShards.Lower.TFf.s0392
  · exact TSPShards.Lower.TFf.s0393
  · exact TSPShards.Lower.TFf.s0394
  · exact TSPShards.Lower.TFf.s0395
  · exact TSPShards.Lower.TFf.s0396
  · exact TSPShards.Lower.TFf.s0397
  · exact TSPShards.Lower.TFf.s0398
  · exact TSPShards.Lower.TFf.s0399
  · exact TSPShards.Lower.TFf.s0400
  · exact TSPShards.Lower.TFf.s0401
  · exact TSPShards.Lower.TFf.s0402
  · exact TSPShards.Lower.TFf.s0403
  · exact TSPShards.Lower.TFf.s0404
  · exact TSPShards.Lower.TFf.s0405
  · exact TSPShards.Lower.TFf.s0406
  · exact TSPShards.Lower.TFf.s0407
  · exact TSPShards.Lower.TFf.s0408
  · exact TSPShards.Lower.TFf.s0409
  · exact TSPShards.Lower.TFf.s0410
  · exact TSPShards.Lower.TFf.s0411
  · exact TSPShards.Lower.TFf.s0412
  · exact TSPShards.Lower.TFf.s0413
  · exact TSPShards.Lower.TFf.s0414
  · exact TSPShards.Lower.TFf.s0415
  · exact TSPShards.Lower.TFf.s0416
  · exact TSPShards.Lower.TFf.s0417
  · exact TSPShards.Lower.TFf.s0418
  · exact TSPShards.Lower.TFf.s0419
  · exact TSPShards.Lower.TFf.s0420
  · exact TSPShards.Lower.TFf.s0421
  · exact TSPShards.Lower.TFf.s0422
  · exact TSPShards.Lower.TFf.s0423
  · exact TSPShards.Lower.TFf.s0424
  · exact TSPShards.Lower.TFf.s0425
  · exact TSPShards.Lower.TFf.s0426
  · exact TSPShards.Lower.TFf.s0427
  · exact TSPShards.Lower.TFf.s0428
  · exact TSPShards.Lower.TFf.s0429
  · exact TSPShards.Lower.TFf.s0430
  · exact TSPShards.Lower.TFf.s0431
  · exact TSPShards.Lower.TFf.s0432
  · exact TSPShards.Lower.TFf.s0433
  · exact TSPShards.Lower.TFf.s0434
  · exact TSPShards.Lower.TFf.s0435
  · exact TSPShards.Lower.TFf.s0436
  · exact TSPShards.Lower.TFf.s0437
  · exact TSPShards.Lower.TFf.s0438
  · exact TSPShards.Lower.TFf.s0439
  · exact TSPShards.Lower.TFf.s0440
  · exact TSPShards.Lower.TFf.s0441
  · exact TSPShards.Lower.TFf.s0442
  · exact TSPShards.Lower.TFf.s0443
  · exact TSPShards.Lower.TFf.s0444
  · exact TSPShards.Lower.TFf.s0445
  · exact TSPShards.Lower.TFf.s0446
  · exact TSPShards.Lower.TFf.s0447

set_option maxRecDepth 100000 in
/-- The T shards 448 to 511 of `m06656` pass. -/
theorem m06656_hT_7 : ∀ k < 64, m06656PT (448 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0448
  · exact TSPShards.Lower.TFf.s0449
  · exact TSPShards.Lower.TFf.s0450
  · exact TSPShards.Lower.TFf.s0451
  · exact TSPShards.Lower.TFf.s0452
  · exact TSPShards.Lower.TFf.s0453
  · exact TSPShards.Lower.TFf.s0454
  · exact TSPShards.Lower.TFf.s0455
  · exact TSPShards.Lower.TFf.s0456
  · exact TSPShards.Lower.TFf.s0457
  · exact TSPShards.Lower.TFf.s0458
  · exact TSPShards.Lower.TFf.s0459
  · exact TSPShards.Lower.TFf.s0460
  · exact TSPShards.Lower.TFf.s0461
  · exact TSPShards.Lower.TFf.s0462
  · exact TSPShards.Lower.TFf.s0463
  · exact TSPShards.Lower.TFf.s0464
  · exact TSPShards.Lower.TFf.s0465
  · exact TSPShards.Lower.TFf.s0466
  · exact TSPShards.Lower.TFf.s0467
  · exact TSPShards.Lower.TFf.s0468
  · exact TSPShards.Lower.TFf.s0469
  · exact TSPShards.Lower.TFf.s0470
  · exact TSPShards.Lower.TFf.s0471
  · exact TSPShards.Lower.TFf.s0472
  · exact TSPShards.Lower.TFf.s0473
  · exact TSPShards.Lower.TFf.s0474
  · exact TSPShards.Lower.TFf.s0475
  · exact TSPShards.Lower.TFf.s0476
  · exact TSPShards.Lower.TFf.s0477
  · exact TSPShards.Lower.TFf.s0478
  · exact TSPShards.Lower.TFf.s0479
  · exact TSPShards.Lower.TFf.s0480
  · exact TSPShards.Lower.TFf.s0481
  · exact TSPShards.Lower.TFf.s0482
  · exact TSPShards.Lower.TFf.s0483
  · exact TSPShards.Lower.TFf.s0484
  · exact TSPShards.Lower.TFf.s0485
  · exact TSPShards.Lower.TFf.s0486
  · exact TSPShards.Lower.TFf.s0487
  · exact TSPShards.Lower.TFf.s0488
  · exact TSPShards.Lower.TFf.s0489
  · exact TSPShards.Lower.TFf.s0490
  · exact TSPShards.Lower.TFf.s0491
  · exact TSPShards.Lower.TFf.s0492
  · exact TSPShards.Lower.TFf.s0493
  · exact TSPShards.Lower.TFf.s0494
  · exact TSPShards.Lower.TFf.s0495
  · exact TSPShards.Lower.TFf.s0496
  · exact TSPShards.Lower.TFf.s0497
  · exact TSPShards.Lower.TFf.s0498
  · exact TSPShards.Lower.TFf.s0499
  · exact TSPShards.Lower.TFf.s0500
  · exact TSPShards.Lower.TFf.s0501
  · exact TSPShards.Lower.TFf.s0502
  · exact TSPShards.Lower.TFf.s0503
  · exact TSPShards.Lower.TFf.s0504
  · exact TSPShards.Lower.TFf.s0505
  · exact TSPShards.Lower.TFf.s0506
  · exact TSPShards.Lower.TFf.s0507
  · exact TSPShards.Lower.TFf.s0508
  · exact TSPShards.Lower.TFf.s0509
  · exact TSPShards.Lower.TFf.s0510
  · exact TSPShards.Lower.TFf.s0511

set_option maxRecDepth 100000 in
/-- The T shards 512 to 575 of `m06656` pass. -/
theorem m06656_hT_8 : ∀ k < 64, m06656PT (512 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0512
  · exact TSPShards.Lower.TFf.s0513
  · exact TSPShards.Lower.TFf.s0514
  · exact TSPShards.Lower.TFf.s0515
  · exact TSPShards.Lower.TFf.s0516
  · exact TSPShards.Lower.TFf.s0517
  · exact TSPShards.Lower.TFf.s0518
  · exact TSPShards.Lower.TFf.s0519
  · exact TSPShards.Lower.TFf.s0520
  · exact TSPShards.Lower.TFf.s0521
  · exact TSPShards.Lower.TFf.s0522
  · exact TSPShards.Lower.TFf.s0523
  · exact TSPShards.Lower.TFf.s0524
  · exact TSPShards.Lower.TFf.s0525
  · exact TSPShards.Lower.TFf.s0526
  · exact TSPShards.Lower.TFf.s0527
  · exact TSPShards.Lower.TFf.s0528
  · exact TSPShards.Lower.TFf.s0529
  · exact TSPShards.Lower.TFf.s0530
  · exact TSPShards.Lower.TFf.s0531
  · exact TSPShards.Lower.TFf.s0532
  · exact TSPShards.Lower.TFf.s0533
  · exact TSPShards.Lower.TFf.s0534
  · exact TSPShards.Lower.TFf.s0535
  · exact TSPShards.Lower.TFf.s0536
  · exact TSPShards.Lower.TFf.s0537
  · exact TSPShards.Lower.TFf.s0538
  · exact TSPShards.Lower.TFf.s0539
  · exact TSPShards.Lower.TFf.s0540
  · exact TSPShards.Lower.TFf.s0541
  · exact TSPShards.Lower.TFf.s0542
  · exact TSPShards.Lower.TFf.s0543
  · exact TSPShards.Lower.TFf.s0544
  · exact TSPShards.Lower.TFf.s0545
  · exact TSPShards.Lower.TFf.s0546
  · exact TSPShards.Lower.TFf.s0547
  · exact TSPShards.Lower.TFf.s0548
  · exact TSPShards.Lower.TFf.s0549
  · exact TSPShards.Lower.TFf.s0550
  · exact TSPShards.Lower.TFf.s0551
  · exact TSPShards.Lower.TFf.s0552
  · exact TSPShards.Lower.TFf.s0553
  · exact TSPShards.Lower.TFf.s0554
  · exact TSPShards.Lower.TFf.s0555
  · exact TSPShards.Lower.TFf.s0556
  · exact TSPShards.Lower.TFf.s0557
  · exact TSPShards.Lower.TFf.s0558
  · exact TSPShards.Lower.TFf.s0559
  · exact TSPShards.Lower.TFf.s0560
  · exact TSPShards.Lower.TFf.s0561
  · exact TSPShards.Lower.TFf.s0562
  · exact TSPShards.Lower.TFf.s0563
  · exact TSPShards.Lower.TFf.s0564
  · exact TSPShards.Lower.TFf.s0565
  · exact TSPShards.Lower.TFf.s0566
  · exact TSPShards.Lower.TFf.s0567
  · exact TSPShards.Lower.TFf.s0568
  · exact TSPShards.Lower.TFf.s0569
  · exact TSPShards.Lower.TFf.s0570
  · exact TSPShards.Lower.TFf.s0571
  · exact TSPShards.Lower.TFf.s0572
  · exact TSPShards.Lower.TFf.s0573
  · exact TSPShards.Lower.TFf.s0574
  · exact TSPShards.Lower.TFf.s0575

set_option maxRecDepth 100000 in
/-- The T shards 576 to 639 of `m06656` pass. -/
theorem m06656_hT_9 : ∀ k < 64, m06656PT (576 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0576
  · exact TSPShards.Lower.TFf.s0577
  · exact TSPShards.Lower.TFf.s0578
  · exact TSPShards.Lower.TFf.s0579
  · exact TSPShards.Lower.TFf.s0580
  · exact TSPShards.Lower.TFf.s0581
  · exact TSPShards.Lower.TFf.s0582
  · exact TSPShards.Lower.TFf.s0583
  · exact TSPShards.Lower.TFf.s0584
  · exact TSPShards.Lower.TFf.s0585
  · exact TSPShards.Lower.TFf.s0586
  · exact TSPShards.Lower.TFf.s0587
  · exact TSPShards.Lower.TFf.s0588
  · exact TSPShards.Lower.TFf.s0589
  · exact TSPShards.Lower.TFf.s0590
  · exact TSPShards.Lower.TFf.s0591
  · exact TSPShards.Lower.TFf.s0592
  · exact TSPShards.Lower.TFf.s0593
  · exact TSPShards.Lower.TFf.s0594
  · exact TSPShards.Lower.TFf.s0595
  · exact TSPShards.Lower.TFf.s0596
  · exact TSPShards.Lower.TFf.s0597
  · exact TSPShards.Lower.TFf.s0598
  · exact TSPShards.Lower.TFf.s0599
  · exact TSPShards.Lower.TFf.s0600
  · exact TSPShards.Lower.TFf.s0601
  · exact TSPShards.Lower.TFf.s0602
  · exact TSPShards.Lower.TFf.s0603
  · exact TSPShards.Lower.TFf.s0604
  · exact TSPShards.Lower.TFf.s0605
  · exact TSPShards.Lower.TFf.s0606
  · exact TSPShards.Lower.TFf.s0607
  · exact TSPShards.Lower.TFf.s0608
  · exact TSPShards.Lower.TFf.s0609
  · exact TSPShards.Lower.TFf.s0610
  · exact TSPShards.Lower.TFf.s0611
  · exact TSPShards.Lower.TFf.s0612
  · exact TSPShards.Lower.TFf.s0613
  · exact TSPShards.Lower.TFf.s0614
  · exact TSPShards.Lower.TFf.s0615
  · exact TSPShards.Lower.TFf.s0616
  · exact TSPShards.Lower.TFf.s0617
  · exact TSPShards.Lower.TFf.s0618
  · exact TSPShards.Lower.TFf.s0619
  · exact TSPShards.Lower.TFf.s0620
  · exact TSPShards.Lower.TFf.s0621
  · exact TSPShards.Lower.TFf.s0622
  · exact TSPShards.Lower.TFf.s0623
  · exact TSPShards.Lower.TFf.s0624
  · exact TSPShards.Lower.TFf.s0625
  · exact TSPShards.Lower.TFf.s0626
  · exact TSPShards.Lower.TFf.s0627
  · exact TSPShards.Lower.TFf.s0628
  · exact TSPShards.Lower.TFf.s0629
  · exact TSPShards.Lower.TFf.s0630
  · exact TSPShards.Lower.TFf.s0631
  · exact TSPShards.Lower.TFf.s0632
  · exact TSPShards.Lower.TFf.s0633
  · exact TSPShards.Lower.TFf.s0634
  · exact TSPShards.Lower.TFf.s0635
  · exact TSPShards.Lower.TFf.s0636
  · exact TSPShards.Lower.TFf.s0637
  · exact TSPShards.Lower.TFf.s0638
  · exact TSPShards.Lower.TFf.s0639

set_option maxRecDepth 100000 in
/-- The T shards 640 to 703 of `m06656` pass. -/
theorem m06656_hT_10 : ∀ k < 64, m06656PT (640 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0640
  · exact TSPShards.Lower.TFf.s0641
  · exact TSPShards.Lower.TFf.s0642
  · exact TSPShards.Lower.TFf.s0643
  · exact TSPShards.Lower.TFf.s0644
  · exact TSPShards.Lower.TFf.s0645
  · exact TSPShards.Lower.TFf.s0646
  · exact TSPShards.Lower.TFf.s0647
  · exact TSPShards.Lower.TFf.s0648
  · exact TSPShards.Lower.TFf.s0649
  · exact TSPShards.Lower.TFf.s0650
  · exact TSPShards.Lower.TFf.s0651
  · exact TSPShards.Lower.TFf.s0652
  · exact TSPShards.Lower.TFf.s0653
  · exact TSPShards.Lower.TFf.s0654
  · exact TSPShards.Lower.TFf.s0655
  · exact TSPShards.Lower.TFf.s0656
  · exact TSPShards.Lower.TFf.s0657
  · exact TSPShards.Lower.TFf.s0658
  · exact TSPShards.Lower.TFf.s0659
  · exact TSPShards.Lower.TFf.s0660
  · exact TSPShards.Lower.TFf.s0661
  · exact TSPShards.Lower.TFf.s0662
  · exact TSPShards.Lower.TFf.s0663
  · exact TSPShards.Lower.TFf.s0664
  · exact TSPShards.Lower.TFf.s0665
  · exact TSPShards.Lower.TFf.s0666
  · exact TSPShards.Lower.TFf.s0667
  · exact TSPShards.Lower.TFf.s0668
  · exact TSPShards.Lower.TFf.s0669
  · exact TSPShards.Lower.TFf.s0670
  · exact TSPShards.Lower.TFf.s0671
  · exact TSPShards.Lower.TFf.s0672
  · exact TSPShards.Lower.TFf.s0673
  · exact TSPShards.Lower.TFf.s0674
  · exact TSPShards.Lower.TFf.s0675
  · exact TSPShards.Lower.TFf.s0676
  · exact TSPShards.Lower.TFf.s0677
  · exact TSPShards.Lower.TFf.s0678
  · exact TSPShards.Lower.TFf.s0679
  · exact TSPShards.Lower.TFf.s0680
  · exact TSPShards.Lower.TFf.s0681
  · exact TSPShards.Lower.TFf.s0682
  · exact TSPShards.Lower.TFf.s0683
  · exact TSPShards.Lower.TFf.s0684
  · exact TSPShards.Lower.TFf.s0685
  · exact TSPShards.Lower.TFf.s0686
  · exact TSPShards.Lower.TFf.s0687
  · exact TSPShards.Lower.TFf.s0688
  · exact TSPShards.Lower.TFf.s0689
  · exact TSPShards.Lower.TFf.s0690
  · exact TSPShards.Lower.TFf.s0691
  · exact TSPShards.Lower.TFf.s0692
  · exact TSPShards.Lower.TFf.s0693
  · exact TSPShards.Lower.TFf.s0694
  · exact TSPShards.Lower.TFf.s0695
  · exact TSPShards.Lower.TFf.s0696
  · exact TSPShards.Lower.TFf.s0697
  · exact TSPShards.Lower.TFf.s0698
  · exact TSPShards.Lower.TFf.s0699
  · exact TSPShards.Lower.TFf.s0700
  · exact TSPShards.Lower.TFf.s0701
  · exact TSPShards.Lower.TFf.s0702
  · exact TSPShards.Lower.TFf.s0703

set_option maxRecDepth 100000 in
/-- The T shards 704 to 767 of `m06656` pass. -/
theorem m06656_hT_11 : ∀ k < 64, m06656PT (704 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0704
  · exact TSPShards.Lower.TFf.s0705
  · exact TSPShards.Lower.TFf.s0706
  · exact TSPShards.Lower.TFf.s0707
  · exact TSPShards.Lower.TFf.s0708
  · exact TSPShards.Lower.TFf.s0709
  · exact TSPShards.Lower.TFf.s0710
  · exact TSPShards.Lower.TFf.s0711
  · exact TSPShards.Lower.TFf.s0712
  · exact TSPShards.Lower.TFf.s0713
  · exact TSPShards.Lower.TFf.s0714
  · exact TSPShards.Lower.TFf.s0715
  · exact TSPShards.Lower.TFf.s0716
  · exact TSPShards.Lower.TFf.s0717
  · exact TSPShards.Lower.TFf.s0718
  · exact TSPShards.Lower.TFf.s0719
  · exact TSPShards.Lower.TFf.s0720
  · exact TSPShards.Lower.TFf.s0721
  · exact TSPShards.Lower.TFf.s0722
  · exact TSPShards.Lower.TFf.s0723
  · exact TSPShards.Lower.TFf.s0724
  · exact TSPShards.Lower.TFf.s0725
  · exact TSPShards.Lower.TFf.s0726
  · exact TSPShards.Lower.TFf.s0727
  · exact TSPShards.Lower.TFf.s0728
  · exact TSPShards.Lower.TFf.s0729
  · exact TSPShards.Lower.TFf.s0730
  · exact TSPShards.Lower.TFf.s0731
  · exact TSPShards.Lower.TFf.s0732
  · exact TSPShards.Lower.TFf.s0733
  · exact TSPShards.Lower.TFf.s0734
  · exact TSPShards.Lower.TFf.s0735
  · exact TSPShards.Lower.TFf.s0736
  · exact TSPShards.Lower.TFf.s0737
  · exact TSPShards.Lower.TFf.s0738
  · exact TSPShards.Lower.TFf.s0739
  · exact TSPShards.Lower.TFf.s0740
  · exact TSPShards.Lower.TFf.s0741
  · exact TSPShards.Lower.TFf.s0742
  · exact TSPShards.Lower.TFf.s0743
  · exact TSPShards.Lower.TFf.s0744
  · exact TSPShards.Lower.TFf.s0745
  · exact TSPShards.Lower.TFf.s0746
  · exact TSPShards.Lower.TFf.s0747
  · exact TSPShards.Lower.TFf.s0748
  · exact TSPShards.Lower.TFf.s0749
  · exact TSPShards.Lower.TFf.s0750
  · exact TSPShards.Lower.TFf.s0751
  · exact TSPShards.Lower.TFf.s0752
  · exact TSPShards.Lower.TFf.s0753
  · exact TSPShards.Lower.TFf.s0754
  · exact TSPShards.Lower.TFf.s0755
  · exact TSPShards.Lower.TFf.s0756
  · exact TSPShards.Lower.TFf.s0757
  · exact TSPShards.Lower.TFf.s0758
  · exact TSPShards.Lower.TFf.s0759
  · exact TSPShards.Lower.TFf.s0760
  · exact TSPShards.Lower.TFf.s0761
  · exact TSPShards.Lower.TFf.s0762
  · exact TSPShards.Lower.TFf.s0763
  · exact TSPShards.Lower.TFf.s0764
  · exact TSPShards.Lower.TFf.s0765
  · exact TSPShards.Lower.TFf.s0766
  · exact TSPShards.Lower.TFf.s0767

set_option maxRecDepth 100000 in
/-- The T shards 768 to 831 of `m06656` pass. -/
theorem m06656_hT_12 : ∀ k < 64, m06656PT (768 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0768
  · exact TSPShards.Lower.TFf.s0769
  · exact TSPShards.Lower.TFf.s0770
  · exact TSPShards.Lower.TFf.s0771
  · exact TSPShards.Lower.TFf.s0772
  · exact TSPShards.Lower.TFf.s0773
  · exact TSPShards.Lower.TFf.s0774
  · exact TSPShards.Lower.TFf.s0775
  · exact TSPShards.Lower.TFf.s0776
  · exact TSPShards.Lower.TFf.s0777
  · exact TSPShards.Lower.TFf.s0778
  · exact TSPShards.Lower.TFf.s0779
  · exact TSPShards.Lower.TFf.s0780
  · exact TSPShards.Lower.TFf.s0781
  · exact TSPShards.Lower.TFf.s0782
  · exact TSPShards.Lower.TFf.s0783
  · exact TSPShards.Lower.TFf.s0784
  · exact TSPShards.Lower.TFf.s0785
  · exact TSPShards.Lower.TFf.s0786
  · exact TSPShards.Lower.TFf.s0787
  · exact TSPShards.Lower.TFf.s0788
  · exact TSPShards.Lower.TFf.s0789
  · exact TSPShards.Lower.TFf.s0790
  · exact TSPShards.Lower.TFf.s0791
  · exact TSPShards.Lower.TFf.s0792
  · exact TSPShards.Lower.TFf.s0793
  · exact TSPShards.Lower.TFf.s0794
  · exact TSPShards.Lower.TFf.s0795
  · exact TSPShards.Lower.TFf.s0796
  · exact TSPShards.Lower.TFf.s0797
  · exact TSPShards.Lower.TFf.s0798
  · exact TSPShards.Lower.TFf.s0799
  · exact TSPShards.Lower.TFf.s0800
  · exact TSPShards.Lower.TFf.s0801
  · exact TSPShards.Lower.TFf.s0802
  · exact TSPShards.Lower.TFf.s0803
  · exact TSPShards.Lower.TFf.s0804
  · exact TSPShards.Lower.TFf.s0805
  · exact TSPShards.Lower.TFf.s0806
  · exact TSPShards.Lower.TFf.s0807
  · exact TSPShards.Lower.TFf.s0808
  · exact TSPShards.Lower.TFf.s0809
  · exact TSPShards.Lower.TFf.s0810
  · exact TSPShards.Lower.TFf.s0811
  · exact TSPShards.Lower.TFf.s0812
  · exact TSPShards.Lower.TFf.s0813
  · exact TSPShards.Lower.TFf.s0814
  · exact TSPShards.Lower.TFf.s0815
  · exact TSPShards.Lower.TFf.s0816
  · exact TSPShards.Lower.TFf.s0817
  · exact TSPShards.Lower.TFf.s0818
  · exact TSPShards.Lower.TFf.s0819
  · exact TSPShards.Lower.TFf.s0820
  · exact TSPShards.Lower.TFf.s0821
  · exact TSPShards.Lower.TFf.s0822
  · exact TSPShards.Lower.TFf.s0823
  · exact TSPShards.Lower.TFf.s0824
  · exact TSPShards.Lower.TFf.s0825
  · exact TSPShards.Lower.TFf.s0826
  · exact TSPShards.Lower.TFf.s0827
  · exact TSPShards.Lower.TFf.s0828
  · exact TSPShards.Lower.TFf.s0829
  · exact TSPShards.Lower.TFf.s0830
  · exact TSPShards.Lower.TFf.s0831

set_option maxRecDepth 100000 in
/-- The T shards 832 to 895 of `m06656` pass. -/
theorem m06656_hT_13 : ∀ k < 64, m06656PT (832 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0832
  · exact TSPShards.Lower.TFf.s0833
  · exact TSPShards.Lower.TFf.s0834
  · exact TSPShards.Lower.TFf.s0835
  · exact TSPShards.Lower.TFf.s0836
  · exact TSPShards.Lower.TFf.s0837
  · exact TSPShards.Lower.TFf.s0838
  · exact TSPShards.Lower.TFf.s0839
  · exact TSPShards.Lower.TFf.s0840
  · exact TSPShards.Lower.TFf.s0841
  · exact TSPShards.Lower.TFf.s0842
  · exact TSPShards.Lower.TFf.s0843
  · exact TSPShards.Lower.TFf.s0844
  · exact TSPShards.Lower.TFf.s0845
  · exact TSPShards.Lower.TFf.s0846
  · exact TSPShards.Lower.TFf.s0847
  · exact TSPShards.Lower.TFf.s0848
  · exact TSPShards.Lower.TFf.s0849
  · exact TSPShards.Lower.TFf.s0850
  · exact TSPShards.Lower.TFf.s0851
  · exact TSPShards.Lower.TFf.s0852
  · exact TSPShards.Lower.TFf.s0853
  · exact TSPShards.Lower.TFf.s0854
  · exact TSPShards.Lower.TFf.s0855
  · exact TSPShards.Lower.TFf.s0856
  · exact TSPShards.Lower.TFf.s0857
  · exact TSPShards.Lower.TFf.s0858
  · exact TSPShards.Lower.TFf.s0859
  · exact TSPShards.Lower.TFf.s0860
  · exact TSPShards.Lower.TFf.s0861
  · exact TSPShards.Lower.TFf.s0862
  · exact TSPShards.Lower.TFf.s0863
  · exact TSPShards.Lower.TFf.s0864
  · exact TSPShards.Lower.TFf.s0865
  · exact TSPShards.Lower.TFf.s0866
  · exact TSPShards.Lower.TFf.s0867
  · exact TSPShards.Lower.TFf.s0868
  · exact TSPShards.Lower.TFf.s0869
  · exact TSPShards.Lower.TFf.s0870
  · exact TSPShards.Lower.TFf.s0871
  · exact TSPShards.Lower.TFf.s0872
  · exact TSPShards.Lower.TFf.s0873
  · exact TSPShards.Lower.TFf.s0874
  · exact TSPShards.Lower.TFf.s0875
  · exact TSPShards.Lower.TFf.s0876
  · exact TSPShards.Lower.TFf.s0877
  · exact TSPShards.Lower.TFf.s0878
  · exact TSPShards.Lower.TFf.s0879
  · exact TSPShards.Lower.TFf.s0880
  · exact TSPShards.Lower.TFf.s0881
  · exact TSPShards.Lower.TFf.s0882
  · exact TSPShards.Lower.TFf.s0883
  · exact TSPShards.Lower.TFf.s0884
  · exact TSPShards.Lower.TFf.s0885
  · exact TSPShards.Lower.TFf.s0886
  · exact TSPShards.Lower.TFf.s0887
  · exact TSPShards.Lower.TFf.s0888
  · exact TSPShards.Lower.TFf.s0889
  · exact TSPShards.Lower.TFf.s0890
  · exact TSPShards.Lower.TFf.s0891
  · exact TSPShards.Lower.TFf.s0892
  · exact TSPShards.Lower.TFf.s0893
  · exact TSPShards.Lower.TFf.s0894
  · exact TSPShards.Lower.TFf.s0895

set_option maxRecDepth 100000 in
/-- The T shards 896 to 959 of `m06656` pass. -/
theorem m06656_hT_14 : ∀ k < 64, m06656PT (896 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0896
  · exact TSPShards.Lower.TFf.s0897
  · exact TSPShards.Lower.TFf.s0898
  · exact TSPShards.Lower.TFf.s0899
  · exact TSPShards.Lower.TFf.s0900
  · exact TSPShards.Lower.TFf.s0901
  · exact TSPShards.Lower.TFf.s0902
  · exact TSPShards.Lower.TFf.s0903
  · exact TSPShards.Lower.TFf.s0904
  · exact TSPShards.Lower.TFf.s0905
  · exact TSPShards.Lower.TFf.s0906
  · exact TSPShards.Lower.TFf.s0907
  · exact TSPShards.Lower.TFf.s0908
  · exact TSPShards.Lower.TFf.s0909
  · exact TSPShards.Lower.TFf.s0910
  · exact TSPShards.Lower.TFf.s0911
  · exact TSPShards.Lower.TFf.s0912
  · exact TSPShards.Lower.TFf.s0913
  · exact TSPShards.Lower.TFf.s0914
  · exact TSPShards.Lower.TFf.s0915
  · exact TSPShards.Lower.TFf.s0916
  · exact TSPShards.Lower.TFf.s0917
  · exact TSPShards.Lower.TFf.s0918
  · exact TSPShards.Lower.TFf.s0919
  · exact TSPShards.Lower.TFf.s0920
  · exact TSPShards.Lower.TFf.s0921
  · exact TSPShards.Lower.TFf.s0922
  · exact TSPShards.Lower.TFf.s0923
  · exact TSPShards.Lower.TFf.s0924
  · exact TSPShards.Lower.TFf.s0925
  · exact TSPShards.Lower.TFf.s0926
  · exact TSPShards.Lower.TFf.s0927
  · exact TSPShards.Lower.TFf.s0928
  · exact TSPShards.Lower.TFf.s0929
  · exact TSPShards.Lower.TFf.s0930
  · exact TSPShards.Lower.TFf.s0931
  · exact TSPShards.Lower.TFf.s0932
  · exact TSPShards.Lower.TFf.s0933
  · exact TSPShards.Lower.TFf.s0934
  · exact TSPShards.Lower.TFf.s0935
  · exact TSPShards.Lower.TFf.s0936
  · exact TSPShards.Lower.TFf.s0937
  · exact TSPShards.Lower.TFf.s0938
  · exact TSPShards.Lower.TFf.s0939
  · exact TSPShards.Lower.TFf.s0940
  · exact TSPShards.Lower.TFf.s0941
  · exact TSPShards.Lower.TFf.s0942
  · exact TSPShards.Lower.TFf.s0943
  · exact TSPShards.Lower.TFf.s0944
  · exact TSPShards.Lower.TFf.s0945
  · exact TSPShards.Lower.TFf.s0946
  · exact TSPShards.Lower.TFf.s0947
  · exact TSPShards.Lower.TFf.s0948
  · exact TSPShards.Lower.TFf.s0949
  · exact TSPShards.Lower.TFf.s0950
  · exact TSPShards.Lower.TFf.s0951
  · exact TSPShards.Lower.TFf.s0952
  · exact TSPShards.Lower.TFf.s0953
  · exact TSPShards.Lower.TFf.s0954
  · exact TSPShards.Lower.TFf.s0955
  · exact TSPShards.Lower.TFf.s0956
  · exact TSPShards.Lower.TFf.s0957
  · exact TSPShards.Lower.TFf.s0958
  · exact TSPShards.Lower.TFf.s0959

set_option maxRecDepth 100000 in
/-- The T shards 960 to 1010 of `m06656` pass. -/
theorem m06656_hT_15 : ∀ k < 51, m06656PT (960 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.TFf.s0960
  · exact TSPShards.Lower.TFf.s0961
  · exact TSPShards.Lower.TFf.s0962
  · exact TSPShards.Lower.TFf.s0963
  · exact TSPShards.Lower.TFf.s0964
  · exact TSPShards.Lower.TFf.s0965
  · exact TSPShards.Lower.TFf.s0966
  · exact TSPShards.Lower.TFf.s0967
  · exact TSPShards.Lower.TFf.s0968
  · exact TSPShards.Lower.TFf.s0969
  · exact TSPShards.Lower.TFf.s0970
  · exact TSPShards.Lower.TFf.s0971
  · exact TSPShards.Lower.TFf.s0972
  · exact TSPShards.Lower.TFf.s0973
  · exact TSPShards.Lower.TFf.s0974
  · exact TSPShards.Lower.TFf.s0975
  · exact TSPShards.Lower.TFf.s0976
  · exact TSPShards.Lower.TFf.s0977
  · exact TSPShards.Lower.TFf.s0978
  · exact TSPShards.Lower.TFf.s0979
  · exact TSPShards.Lower.TFf.s0980
  · exact TSPShards.Lower.TFf.s0981
  · exact TSPShards.Lower.TFf.s0982
  · exact TSPShards.Lower.TFf.s0983
  · exact TSPShards.Lower.TFf.s0984
  · exact TSPShards.Lower.TFf.s0985
  · exact TSPShards.Lower.TFf.s0986
  · exact TSPShards.Lower.TFf.s0987
  · exact TSPShards.Lower.TFf.s0988
  · exact TSPShards.Lower.TFf.s0989
  · exact TSPShards.Lower.TFf.s0990
  · exact TSPShards.Lower.TFf.s0991
  · exact TSPShards.Lower.TFf.s0992
  · exact TSPShards.Lower.TFf.s0993
  · exact TSPShards.Lower.TFf.s0994
  · exact TSPShards.Lower.TFf.s0995
  · exact TSPShards.Lower.TFf.s0996
  · exact TSPShards.Lower.TFf.s0997
  · exact TSPShards.Lower.TFf.s0998
  · exact TSPShards.Lower.TFf.s0999
  · exact TSPShards.Lower.TFf.s1000
  · exact TSPShards.Lower.TFf.s1001
  · exact TSPShards.Lower.TFf.s1002
  · exact TSPShards.Lower.TFf.s1003
  · exact TSPShards.Lower.TFf.s1004
  · exact TSPShards.Lower.TFf.s1005
  · exact TSPShards.Lower.TFf.s1006
  · exact TSPShards.Lower.TFf.s1007
  · exact TSPShards.Lower.TFf.s1008
  · exact TSPShards.Lower.TFf.s1009
  · exact TSPShards.Lower.TFf.s1010

/-- The 1011 T shards of `m06656` pass (the 16 chunks joined). -/
theorem m06656_hT : ∀ k < 1011, m06656PT k := by
  have h1 := m06656_ltAdd (P := m06656PT) (m := 64) (n := 64) m06656_hT_0 m06656_hT_1
  have h2 := m06656_ltAdd (P := m06656PT) (m := 128) (n := 64) h1 m06656_hT_2
  have h3 := m06656_ltAdd (P := m06656PT) (m := 192) (n := 64) h2 m06656_hT_3
  have h4 := m06656_ltAdd (P := m06656PT) (m := 256) (n := 64) h3 m06656_hT_4
  have h5 := m06656_ltAdd (P := m06656PT) (m := 320) (n := 64) h4 m06656_hT_5
  have h6 := m06656_ltAdd (P := m06656PT) (m := 384) (n := 64) h5 m06656_hT_6
  have h7 := m06656_ltAdd (P := m06656PT) (m := 448) (n := 64) h6 m06656_hT_7
  have h8 := m06656_ltAdd (P := m06656PT) (m := 512) (n := 64) h7 m06656_hT_8
  have h9 := m06656_ltAdd (P := m06656PT) (m := 576) (n := 64) h8 m06656_hT_9
  have h10 := m06656_ltAdd (P := m06656PT) (m := 640) (n := 64) h9 m06656_hT_10
  have h11 := m06656_ltAdd (P := m06656PT) (m := 704) (n := 64) h10 m06656_hT_11
  have h12 := m06656_ltAdd (P := m06656PT) (m := 768) (n := 64) h11 m06656_hT_12
  have h13 := m06656_ltAdd (P := m06656PT) (m := 832) (n := 64) h12 m06656_hT_13
  have h14 := m06656_ltAdd (P := m06656PT) (m := 896) (n := 64) h13 m06656_hT_14
  have h15 := m06656_ltAdd (P := m06656PT) (m := 960) (n := 51) h14 m06656_hT_15
  exact h15

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The sum of the T bounds of `m06656` is at least `176846506020797389089154 / 10^25` (exact in
natural numbers). -/
theorem m06656_sumT :
    (176846506020797389089154 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 1011, WP_N11.fval (m06656BT k) :=
  sum_fval_ge _ _ (fun _ => rfl) 1011 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T bound of `m06656` (Proposition 6.7 (`prop:Tcells`)). -/
theorem m06656_T : ∃ C : TCells kappa0 c0, (176846506020797389089154 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    TCells_of_rangesFast ⟨3/4000, 1001/1000, 11/2, 100049/100000, 9, 8, 1/800⟩ 1011 m06656CutT
      m06656BT m06656CutT_mono m06656_hT
  exact ⟨C, le_trans m06656_sumT hC⟩

set_option maxRecDepth 100000 in
/-- Cuts of the T2 shards of `m06656` (Proposition 8.12 (`prop:cells2`) on T2 h = 2^-10 (WP-N12a)).
-/
def m06656CutsT2 : List ℕ :=
    [2, 17, 31, 45, 57, 69, 82, 97, 112, 125, 136, 146, 155, 163, 171, 179, 186, 193, 199, 205, 211,
     217, 223, 229, 235, 241, 247, 253, 259, 265, 271, 277, 283, 289, 295, 301, 307, 313, 319, 325,
     332, 339, 346, 353, 360, 367, 374, 381, 388, 395, 402, 409, 416, 423, 430, 437, 445, 453, 461,
     469, 476, 484, 491, 499, 507, 516, 525, 533, 541, 550, 560, 570, 580, 590, 600, 611, 622, 633,
     645, 657, 669, 682, 695, 709, 723, 738, 753, 769, 785, 802, 820, 838, 857, 877, 898, 921]

/-- The cut function of the T2 shards of `m06656`. -/
def m06656CutT2 (k : ℕ) : ℕ :=
  List.getD m06656CutsT2 k 921

set_option maxRecDepth 100000 in
/-- Bounds of the T2 shards of `m06656`, as bit patterns of doubles. -/
def m06656BitsT2 : List UInt64 :=
    [2570205909596226763, 4052089861763878934, 4340999434314023410, 4433296726410184635,
     4480743722783570744, 4509322408931900582, 4528631156344080009, 4540093453065948418,
     4545337197159464232, 4547573419176374553, 4548956165759299599, 4549352495777801662,
     4549357850339172267, 4549798860361966157, 4550136741686219942, 4549587304557814360,
     4549714836314023666, 4548979992785912442, 4549008405270542033, 4549012669501819194,
     4548995839672975798, 4548961377846072170, 4548911754391401154, 4548849427268691333,
     4548776774725270320, 4548695414787155064, 4548578677855670557, 4548391181917021766,
     4548194931445769139, 4547992341543135281, 4547785007717586349, 4547574478757245535,
     4547362204304516816, 4547149132467736014, 4546936293218696464, 4546724477162675993,
     4546514295581282162, 4546306364956577061, 4546101109306930458, 4546924568087019106,
     4546654765880672315, 4546390792302096289, 4546132991957248513, 4545881609870544039,
     4545636816025685145, 4545398714840457599, 4545167361621578621, 4544942773187044428,
     4544724934877242108, 4544513805577435630, 4544309322588158138, 4544090787372276605,
     4543707895980839552, 4543337734136307487, 4542980070449934855, 4543679997589807697,
     4543246712628457556, 4542830843475966672, 4542431920860336955, 4541204251869747548,
     4541727953841009807, 4540612578492379873, 4541078712388636504, 4540753732722548603,
     4541086543578649267, 4540712680145227572, 4539793122853034857, 4539422054508056004,
     4539770314020899981, 4539927378385551065, 4539512862353297802, 4538841425025572445,
     4538210064696122810, 4537616888446050379, 4537674671731203475, 4537046802956182198,
     4536462377865317378, 4536375052024388958, 4535778600458166172, 4535229314647251190,
     4534964628115743398, 4533884325717853314, 4533385904113054444, 4532360277242070607,
     4531787353933253272, 4530849803478138903, 4529888986730076174, 4528247794758428285,
     4527112131508334271, 4525798346636726007, 4523269778218276023, 4521166614505464373,
     4517779560235420858, 4512846801419367867, 4502085203436885525]

/-- The bounds of the T2 shards of `m06656` as doubles. -/
def m06656BT2 (k : ℕ) : Float :=
  Float.ofBits (List.getD m06656BitsT2 k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The cuts of the T2 shards of `m06656` are monotone. -/
theorem m06656CutT2_mono : Monotone m06656CutT2 :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

/-- The check of shard `k` of the T2 shards of `m06656`. -/
def m06656PT2 (k : ℕ) : Prop :=
  TSPCheck.T2Ring.rangeFloat ⟨10, 1/1600, 23/40, 1/50, 192⟩ (m06656CutT2 k) (m06656CutT2 (k + 1))
    (m06656BT2 k) = true

set_option maxRecDepth 100000 in
/-- The T2 shards 0 to 63 of `m06656` pass. -/
theorem m06656_hT2_0 : ∀ k < 64, m06656PT2 k := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T2Rh10.s00
  · exact TSPShards.Lower.T2Rh10.s01
  · exact TSPShards.Lower.T2Rh10.s02
  · exact TSPShards.Lower.T2Rh10.s03
  · exact TSPShards.Lower.T2Rh10.s04
  · exact TSPShards.Lower.T2Rh10.s05
  · exact TSPShards.Lower.T2Rh10.s06
  · exact TSPShards.Lower.T2Rh10.s07
  · exact TSPShards.Lower.T2Rh10.s08
  · exact TSPShards.Lower.T2Rh10.s09
  · exact TSPShards.Lower.T2Rh10.s10
  · exact TSPShards.Lower.T2Rh10.s11
  · exact TSPShards.Lower.T2Rh10.s12
  · exact TSPShards.Lower.T2Rh10.s13
  · exact TSPShards.Lower.T2Rh10.s14
  · exact TSPShards.Lower.T2Rh10.s15
  · exact TSPShards.Lower.T2Rh10.s16
  · exact TSPShards.Lower.T2Rh10.s17
  · exact TSPShards.Lower.T2Rh10.s18
  · exact TSPShards.Lower.T2Rh10.s19
  · exact TSPShards.Lower.T2Rh10.s20
  · exact TSPShards.Lower.T2Rh10.s21
  · exact TSPShards.Lower.T2Rh10.s22
  · exact TSPShards.Lower.T2Rh10.s23
  · exact TSPShards.Lower.T2Rh10.s24
  · exact TSPShards.Lower.T2Rh10.s25
  · exact TSPShards.Lower.T2Rh10.s26
  · exact TSPShards.Lower.T2Rh10.s27
  · exact TSPShards.Lower.T2Rh10.s28
  · exact TSPShards.Lower.T2Rh10.s29
  · exact TSPShards.Lower.T2Rh10.s30
  · exact TSPShards.Lower.T2Rh10.s31
  · exact TSPShards.Lower.T2Rh10.s32
  · exact TSPShards.Lower.T2Rh10.s33
  · exact TSPShards.Lower.T2Rh10.s34
  · exact TSPShards.Lower.T2Rh10.s35
  · exact TSPShards.Lower.T2Rh10.s36
  · exact TSPShards.Lower.T2Rh10.s37
  · exact TSPShards.Lower.T2Rh10.s38
  · exact TSPShards.Lower.T2Rh10.s39
  · exact TSPShards.Lower.T2Rh10.s40
  · exact TSPShards.Lower.T2Rh10.s41
  · exact TSPShards.Lower.T2Rh10.s42
  · exact TSPShards.Lower.T2Rh10.s43
  · exact TSPShards.Lower.T2Rh10.s44
  · exact TSPShards.Lower.T2Rh10.s45
  · exact TSPShards.Lower.T2Rh10.s46
  · exact TSPShards.Lower.T2Rh10.s47
  · exact TSPShards.Lower.T2Rh10.s48
  · exact TSPShards.Lower.T2Rh10.s49
  · exact TSPShards.Lower.T2Rh10.s50
  · exact TSPShards.Lower.T2Rh10.s51
  · exact TSPShards.Lower.T2Rh10.s52
  · exact TSPShards.Lower.T2Rh10.s53
  · exact TSPShards.Lower.T2Rh10.s54
  · exact TSPShards.Lower.T2Rh10.s55
  · exact TSPShards.Lower.T2Rh10.s56
  · exact TSPShards.Lower.T2Rh10.s57
  · exact TSPShards.Lower.T2Rh10.s58
  · exact TSPShards.Lower.T2Rh10.s59
  · exact TSPShards.Lower.T2Rh10.s60
  · exact TSPShards.Lower.T2Rh10.s61
  · exact TSPShards.Lower.T2Rh10.s62
  · exact TSPShards.Lower.T2Rh10.s63

set_option maxRecDepth 100000 in
/-- The T2 shards 64 to 94 of `m06656` pass. -/
theorem m06656_hT2_1 : ∀ k < 31, m06656PT2 (64 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T2Rh10.s64
  · exact TSPShards.Lower.T2Rh10.s65
  · exact TSPShards.Lower.T2Rh10.s66
  · exact TSPShards.Lower.T2Rh10.s67
  · exact TSPShards.Lower.T2Rh10.s68
  · exact TSPShards.Lower.T2Rh10.s69
  · exact TSPShards.Lower.T2Rh10.s70
  · exact TSPShards.Lower.T2Rh10.s71
  · exact TSPShards.Lower.T2Rh10.s72
  · exact TSPShards.Lower.T2Rh10.s73
  · exact TSPShards.Lower.T2Rh10.s74
  · exact TSPShards.Lower.T2Rh10.s75
  · exact TSPShards.Lower.T2Rh10.s76
  · exact TSPShards.Lower.T2Rh10.s77
  · exact TSPShards.Lower.T2Rh10.s78
  · exact TSPShards.Lower.T2Rh10.s79
  · exact TSPShards.Lower.T2Rh10.s80
  · exact TSPShards.Lower.T2Rh10.s81
  · exact TSPShards.Lower.T2Rh10.s82
  · exact TSPShards.Lower.T2Rh10.s83
  · exact TSPShards.Lower.T2Rh10.s84
  · exact TSPShards.Lower.T2Rh10.s85
  · exact TSPShards.Lower.T2Rh10.s86
  · exact TSPShards.Lower.T2Rh10.s87
  · exact TSPShards.Lower.T2Rh10.s88
  · exact TSPShards.Lower.T2Rh10.s89
  · exact TSPShards.Lower.T2Rh10.s90
  · exact TSPShards.Lower.T2Rh10.s91
  · exact TSPShards.Lower.T2Rh10.s92
  · exact TSPShards.Lower.T2Rh10.s93
  · exact TSPShards.Lower.T2Rh10.s94

/-- The 95 T2 shards of `m06656` pass (the 2 chunks joined). -/
theorem m06656_hT2 : ∀ k < 95, m06656PT2 k := by
  have h1 := m06656_ltAdd (P := m06656PT2) (m := 64) (n := 31) m06656_hT2_0 m06656_hT2_1
  exact h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The sum of the T2 bounds of `m06656` is at least `59144067355547321229862 / 10^25` (exact in
natural numbers). -/
theorem m06656_sumT2 :
    (59144067355547321229862 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 95, WP_N11.fval (m06656BT2 k) :=
  sum_fval_ge _ _ (fun _ => rfl) 95 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T2 bound of `m06656` (Proposition 8.12 (`prop:cells2`)). -/
theorem m06656_T2 : ∃ C : T2Cells kappa0 c0, (59144067355547321229862 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    T2Cells_of_rangesRingFloat ⟨10, 1/1600, 23/40, 1/50, 192⟩ 95 m06656CutT2 m06656BT2
      m06656CutT2_mono m06656_hT2
  exact ⟨C, le_trans m06656_sumT2 hC⟩

set_option maxRecDepth 100000 in
/-- Cuts of the T3 shards of `m06656` (Proposition 8.18 (`prop:cells3`) on T3 h = 2^-9 (WP-N12b)).
-/
def m06656CutsT3 : List ℕ :=
    [7168, 7680, 8192, 8704, 9216, 9728, 10240, 10752, 11264, 11776, 12288, 12800, 13312, 13824,
     14336, 14848, 15360, 15872, 16384, 16896, 17408, 17920, 18432, 18944, 19456, 19968, 20480,
     20992, 21504, 22016, 22528, 23040, 23552, 24064, 24576, 25088, 25600, 26112, 26624, 27136,
     27648, 28160, 28672, 29184, 29696, 30208, 30720, 31232, 31744, 32256, 32768, 33280, 33792,
     34304, 34816, 35328, 35840, 36352, 36864, 37376, 37888, 38400, 38912, 39424, 39936, 40448,
     40960, 41472, 41984, 42496, 43008, 43520, 44032, 44544, 45056, 45568, 46080, 46592, 47104,
     47616, 48128, 48640, 49152, 49664, 50176, 50688, 51200, 51712, 52224, 52736, 53248, 53760,
     54272, 54784, 55296, 55808, 56320, 56832, 57344, 57856, 58368, 58880, 59392, 59904, 60416,
     60928, 61440, 61952, 62464, 62976, 63488, 64000, 64512, 65024, 65536, 66048, 66560, 67072,
     67584, 68096, 68608, 69120, 69632, 70144, 70656, 71168, 71680, 72192, 72704, 73216, 73728,
     74240, 74752, 75264, 75776, 76288, 76800, 77312, 77824, 78336, 78848, 79360, 79872, 80384,
     80896, 81408, 81920, 82432, 82944, 83456, 83968, 84480, 84992, 85504, 86016, 86528, 87040,
     87552, 88064, 88576, 89088, 89600, 90112, 90624, 91136, 91648, 92160, 92672, 93184, 93696,
     94208, 94720, 95232, 95744, 96256, 96768, 97280, 97792, 98304, 98816, 99328, 99840, 100352,
     100864, 101376, 101888, 102400, 102912, 103424, 103936, 104448, 104960, 105472, 105984, 106496,
     107008, 107520, 108032, 108544, 109056, 109568, 110080, 110592, 111104, 111616, 112128, 112640,
     113152, 113664, 114176, 114688, 115200, 115712, 116224, 116736, 117760, 118784, 119808, 120832,
     121856, 122880, 123904, 124928, 125952, 126976, 128512, 130048, 131584, 133120, 134656, 136192,
     137728, 139264, 140800, 142336, 143872, 145920, 147968, 150016, 152064, 154112, 156160, 158720,
     161280, 163840, 166400, 169472, 172544, 176128, 180224, 185344, 190976, 196608, 202240, 205312]

/-- The cut function of the T3 shards of `m06656`. -/
def m06656CutT3 (k : ℕ) : ℕ :=
  List.getD m06656CutsT3 k 205312

set_option maxRecDepth 100000 in
/-- Bounds of the T3 shards of `m06656`, as bit patterns of doubles. -/
def m06656BitsT3 : List UInt64 :=
    [3982650411507091786, 4076251285387186922, 4142499960924948779, 4196508818967049855,
     4240964286202603571, 4278430065017502061, 4309632092921574405, 4336058237620015499,
     4358822840845858580, 4378289488822092097, 4395482025105564172, 4409958224716290600,
     4422991873483746007, 4434159715172681936, 4444371254625493662, 4453220154166395966,
     4460942402599998285, 4468154011817106999, 4474274946625219250, 4480070673216959831,
     4485310897079533822, 4489910430523068712, 4493918455972301339, 4497492376715256345,
     4500822725787271217, 4504093145008588623, 4506772162106728526, 4509272553418866590,
     4511696482805990652, 4513704036461042205, 4515634148708860522, 4517542600026686625,
     4518927099143676133, 4520532095648758066, 4521984103833858174, 4523001366454436793,
     4524116980887510293, 4525323902157057767, 4526363388038077595, 4527040048453763320,
     4527742481711926052, 4528464845647445755, 4529197929488670966, 4529935973413027488,
     4530645368678778965, 4531007419605111989, 4531362219213881520, 4531708440929138740,
     4532044148631116372, 4532367490095577067, 4532676900999781150, 4532971097082637278,
     4533249061661364777, 4533510029143134700, 4533753465084490066, 4533979045069474079,
     4534186633014349292, 4534376258927206151, 4534548097182474919, 4534702446070025338,
     4534839707794406306, 4534960370935065781, 4535065149967833049, 4535139684896193030,
     4535176988771614092, 4535207240055341011, 4535230789402228297, 4535247992363183650,
     4535259205374516744, 4535264782702234541, 4535265073640209234, 4535260420222445603,
     4535251155460889943, 4535237601932936848, 4535220070702216454, 4535198860377908313,
     4535174256841480830, 4535146532595561659, 4535107143163496822, 4535040832639685904,
     4534969746814309972, 4534894324891189280, 4534814980631344247, 4534732102694663952,
     4534646055872300209, 4534557182058551669, 4534465800676799555, 4534372210101249643,
     4534276688607036624, 4534179494888911871, 4534080869891503517, 4533981037578382220,
     4533880205308291181, 4533778564995542115, 4533676320898269899, 4533573616828289139,
     4533470594928467757, 4533367395065862237, 4533264146136036711, 4533160966722639284,
     4533057965580971307, 4532955242396242489, 4532852888501402928, 4532750987241862605,
     4532649614679172111, 4532548840094856271, 4532448726455467557, 4532349330853561155,
     4532250704797101907, 4532152894795566488, 4532055949530962201, 4531959900934481560,
     4531864779841847156, 4531770616167645603, 4531677436213121472, 4531585263099368097,
     4531494116907123201, 4531404015086757685, 4531314972553734679, 4531227001821065046,
     4531140113196340990, 4531054315097869297, 4530969614105374338, 4530886015062507723,
     4530803521227669504, 4530722134521061560, 4530641856627285534, 4530504146810715233,
     4530348015563176400, 4530194089116692442, 4530042360185880818, 4529892819797910564,
     4529745457260764080, 4529600260707470873, 4529457216952807069, 4529316311565643847,
     4529177528912502626, 4529040852642536139, 4528906265541552756, 4528773749505216001,
     4528643285591350475, 4528514854512802072, 4528388436491215002, 4528264010944003065,
     4528141556811920081, 4528021052941957947, 4527902477829675672, 4527785809583091202,
     4527671025982641004, 4527558104788031274, 4527447023687913367, 4527337759998696821,
     4527230290967648670, 4527124593898592628, 4527020646088147122, 4526918424732995865,
     4526817906878905721, 4526719069885533093, 4526621891092354216, 4526526347863824304,
     4526432417465117654, 4526340077548385279, 4526249305840094332, 4526160080090645632,
     4526027130661797818, 4525854730480351116, 4525685290782031428, 4525518768383475863,
     4525355120244952626, 4525194304152930797, 4525036278257654960, 4524881000953824123,
     4524728430734399770, 4524578527069369444, 4524431249714117336, 4524286558787171979,
     4524144414458789463, 4524004777964910166, 4523867610766612532, 4523732874790751346,
     4523600531962676819, 4523470545290941491, 4523342878056877942, 4523217493984897511,
     4523094356796419227, 4522973431297575329, 4522854682588409367, 4522738076177514871,
     4522623577578152409, 4522511153400305173, 4522400770507612054, 4522292396163124142,
     4522185997713626894, 4522081543418839084, 4521979001994513940, 4521878342378350149,
     4521779533654680169, 4521682545777134986, 4521560672499415551, 4521373803073816245,
     4521190398970368356, 4521010403379917588, 4520833760465396553, 4520660414662588505,
     4520490310785874442, 4520323395124267828, 4520159615118197270, 4519998918253977706,
     4519841252459085038, 4519686567096596810, 4519534812676356167, 4519385939612786566,
     4519239898850466880, 4519096642669747363, 4523390810630012409, 4523120424358334261,
     4522860351335092634, 4522610241237121193, 4522369755160849429, 4522138563576311991,
     4521916347788398413, 4521702798022663257, 4521381203787878527, 4520986988402797247,
     4523042945702456773, 4522642088920293146, 4522265077485277823, 4521910655719053125,
     4521541227598523349, 4520915674973936478, 4520328456791469411, 4519777505823888323,
     4519260853515344137, 4518776626718523309, 4518323044165101938, 4519572679718756072,
     4518881791499660456, 4518250342097279962, 4517673882648980695, 4517148258798349446,
     4516228759969401193, 4517045302229577058, 4515839025631674051, 4514772272164749982,
     4513831244496650086, 4513893133005457019, 4512874089588553611, 4512560094580790287,
     4511483413777257337, 4510677084316345576, 4508732122976062957, 4505447160379961501,
     4502022164348065731, 4495135377479285497]

/-- The bounds of the T3 shards of `m06656` as doubles. -/
def m06656BT3 (k : ℕ) : Float :=
  Float.ofBits (List.getD m06656BitsT3 k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The cuts of the T3 shards of `m06656` are monotone. -/
theorem m06656CutT3_mono : Monotone m06656CutT3 :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

/-- The check of shard `k` of the T3 shards of `m06656`. -/
def m06656PT3 (k : ℕ) : Prop :=
  TSPCheck.T3B.blockFloat ⟨9, 1/800, 1/2, 1/200, 1/25, 48⟩ (m06656CutT3 k) (m06656CutT3 (k + 1))
    (m06656BT3 k) = true

set_option maxRecDepth 100000 in
/-- The T3 shards 0 to 63 of `m06656` pass. -/
theorem m06656_hT3_0 : ∀ k < 64, m06656PT3 k := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T3Bh9.s000
  · exact TSPShards.Lower.T3Bh9.s001
  · exact TSPShards.Lower.T3Bh9.s002
  · exact TSPShards.Lower.T3Bh9.s003
  · exact TSPShards.Lower.T3Bh9.s004
  · exact TSPShards.Lower.T3Bh9.s005
  · exact TSPShards.Lower.T3Bh9.s006
  · exact TSPShards.Lower.T3Bh9.s007
  · exact TSPShards.Lower.T3Bh9.s008
  · exact TSPShards.Lower.T3Bh9.s009
  · exact TSPShards.Lower.T3Bh9.s010
  · exact TSPShards.Lower.T3Bh9.s011
  · exact TSPShards.Lower.T3Bh9.s012
  · exact TSPShards.Lower.T3Bh9.s013
  · exact TSPShards.Lower.T3Bh9.s014
  · exact TSPShards.Lower.T3Bh9.s015
  · exact TSPShards.Lower.T3Bh9.s016
  · exact TSPShards.Lower.T3Bh9.s017
  · exact TSPShards.Lower.T3Bh9.s018
  · exact TSPShards.Lower.T3Bh9.s019
  · exact TSPShards.Lower.T3Bh9.s020
  · exact TSPShards.Lower.T3Bh9.s021
  · exact TSPShards.Lower.T3Bh9.s022
  · exact TSPShards.Lower.T3Bh9.s023
  · exact TSPShards.Lower.T3Bh9.s024
  · exact TSPShards.Lower.T3Bh9.s025
  · exact TSPShards.Lower.T3Bh9.s026
  · exact TSPShards.Lower.T3Bh9.s027
  · exact TSPShards.Lower.T3Bh9.s028
  · exact TSPShards.Lower.T3Bh9.s029
  · exact TSPShards.Lower.T3Bh9.s030
  · exact TSPShards.Lower.T3Bh9.s031
  · exact TSPShards.Lower.T3Bh9.s032
  · exact TSPShards.Lower.T3Bh9.s033
  · exact TSPShards.Lower.T3Bh9.s034
  · exact TSPShards.Lower.T3Bh9.s035
  · exact TSPShards.Lower.T3Bh9.s036
  · exact TSPShards.Lower.T3Bh9.s037
  · exact TSPShards.Lower.T3Bh9.s038
  · exact TSPShards.Lower.T3Bh9.s039
  · exact TSPShards.Lower.T3Bh9.s040
  · exact TSPShards.Lower.T3Bh9.s041
  · exact TSPShards.Lower.T3Bh9.s042
  · exact TSPShards.Lower.T3Bh9.s043
  · exact TSPShards.Lower.T3Bh9.s044
  · exact TSPShards.Lower.T3Bh9.s045
  · exact TSPShards.Lower.T3Bh9.s046
  · exact TSPShards.Lower.T3Bh9.s047
  · exact TSPShards.Lower.T3Bh9.s048
  · exact TSPShards.Lower.T3Bh9.s049
  · exact TSPShards.Lower.T3Bh9.s050
  · exact TSPShards.Lower.T3Bh9.s051
  · exact TSPShards.Lower.T3Bh9.s052
  · exact TSPShards.Lower.T3Bh9.s053
  · exact TSPShards.Lower.T3Bh9.s054
  · exact TSPShards.Lower.T3Bh9.s055
  · exact TSPShards.Lower.T3Bh9.s056
  · exact TSPShards.Lower.T3Bh9.s057
  · exact TSPShards.Lower.T3Bh9.s058
  · exact TSPShards.Lower.T3Bh9.s059
  · exact TSPShards.Lower.T3Bh9.s060
  · exact TSPShards.Lower.T3Bh9.s061
  · exact TSPShards.Lower.T3Bh9.s062
  · exact TSPShards.Lower.T3Bh9.s063

set_option maxRecDepth 100000 in
/-- The T3 shards 64 to 127 of `m06656` pass. -/
theorem m06656_hT3_1 : ∀ k < 64, m06656PT3 (64 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T3Bh9.s064
  · exact TSPShards.Lower.T3Bh9.s065
  · exact TSPShards.Lower.T3Bh9.s066
  · exact TSPShards.Lower.T3Bh9.s067
  · exact TSPShards.Lower.T3Bh9.s068
  · exact TSPShards.Lower.T3Bh9.s069
  · exact TSPShards.Lower.T3Bh9.s070
  · exact TSPShards.Lower.T3Bh9.s071
  · exact TSPShards.Lower.T3Bh9.s072
  · exact TSPShards.Lower.T3Bh9.s073
  · exact TSPShards.Lower.T3Bh9.s074
  · exact TSPShards.Lower.T3Bh9.s075
  · exact TSPShards.Lower.T3Bh9.s076
  · exact TSPShards.Lower.T3Bh9.s077
  · exact TSPShards.Lower.T3Bh9.s078
  · exact TSPShards.Lower.T3Bh9.s079
  · exact TSPShards.Lower.T3Bh9.s080
  · exact TSPShards.Lower.T3Bh9.s081
  · exact TSPShards.Lower.T3Bh9.s082
  · exact TSPShards.Lower.T3Bh9.s083
  · exact TSPShards.Lower.T3Bh9.s084
  · exact TSPShards.Lower.T3Bh9.s085
  · exact TSPShards.Lower.T3Bh9.s086
  · exact TSPShards.Lower.T3Bh9.s087
  · exact TSPShards.Lower.T3Bh9.s088
  · exact TSPShards.Lower.T3Bh9.s089
  · exact TSPShards.Lower.T3Bh9.s090
  · exact TSPShards.Lower.T3Bh9.s091
  · exact TSPShards.Lower.T3Bh9.s092
  · exact TSPShards.Lower.T3Bh9.s093
  · exact TSPShards.Lower.T3Bh9.s094
  · exact TSPShards.Lower.T3Bh9.s095
  · exact TSPShards.Lower.T3Bh9.s096
  · exact TSPShards.Lower.T3Bh9.s097
  · exact TSPShards.Lower.T3Bh9.s098
  · exact TSPShards.Lower.T3Bh9.s099
  · exact TSPShards.Lower.T3Bh9.s100
  · exact TSPShards.Lower.T3Bh9.s101
  · exact TSPShards.Lower.T3Bh9.s102
  · exact TSPShards.Lower.T3Bh9.s103
  · exact TSPShards.Lower.T3Bh9.s104
  · exact TSPShards.Lower.T3Bh9.s105
  · exact TSPShards.Lower.T3Bh9.s106
  · exact TSPShards.Lower.T3Bh9.s107
  · exact TSPShards.Lower.T3Bh9.s108
  · exact TSPShards.Lower.T3Bh9.s109
  · exact TSPShards.Lower.T3Bh9.s110
  · exact TSPShards.Lower.T3Bh9.s111
  · exact TSPShards.Lower.T3Bh9.s112
  · exact TSPShards.Lower.T3Bh9.s113
  · exact TSPShards.Lower.T3Bh9.s114
  · exact TSPShards.Lower.T3Bh9.s115
  · exact TSPShards.Lower.T3Bh9.s116
  · exact TSPShards.Lower.T3Bh9.s117
  · exact TSPShards.Lower.T3Bh9.s118
  · exact TSPShards.Lower.T3Bh9.s119
  · exact TSPShards.Lower.T3Bh9.s120
  · exact TSPShards.Lower.T3Bh9.s121
  · exact TSPShards.Lower.T3Bh9.s122
  · exact TSPShards.Lower.T3Bh9.s123
  · exact TSPShards.Lower.T3Bh9.s124
  · exact TSPShards.Lower.T3Bh9.s125
  · exact TSPShards.Lower.T3Bh9.s126
  · exact TSPShards.Lower.T3Bh9.s127

set_option maxRecDepth 100000 in
/-- The T3 shards 128 to 191 of `m06656` pass. -/
theorem m06656_hT3_2 : ∀ k < 64, m06656PT3 (128 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T3Bh9.s128
  · exact TSPShards.Lower.T3Bh9.s129
  · exact TSPShards.Lower.T3Bh9.s130
  · exact TSPShards.Lower.T3Bh9.s131
  · exact TSPShards.Lower.T3Bh9.s132
  · exact TSPShards.Lower.T3Bh9.s133
  · exact TSPShards.Lower.T3Bh9.s134
  · exact TSPShards.Lower.T3Bh9.s135
  · exact TSPShards.Lower.T3Bh9.s136
  · exact TSPShards.Lower.T3Bh9.s137
  · exact TSPShards.Lower.T3Bh9.s138
  · exact TSPShards.Lower.T3Bh9.s139
  · exact TSPShards.Lower.T3Bh9.s140
  · exact TSPShards.Lower.T3Bh9.s141
  · exact TSPShards.Lower.T3Bh9.s142
  · exact TSPShards.Lower.T3Bh9.s143
  · exact TSPShards.Lower.T3Bh9.s144
  · exact TSPShards.Lower.T3Bh9.s145
  · exact TSPShards.Lower.T3Bh9.s146
  · exact TSPShards.Lower.T3Bh9.s147
  · exact TSPShards.Lower.T3Bh9.s148
  · exact TSPShards.Lower.T3Bh9.s149
  · exact TSPShards.Lower.T3Bh9.s150
  · exact TSPShards.Lower.T3Bh9.s151
  · exact TSPShards.Lower.T3Bh9.s152
  · exact TSPShards.Lower.T3Bh9.s153
  · exact TSPShards.Lower.T3Bh9.s154
  · exact TSPShards.Lower.T3Bh9.s155
  · exact TSPShards.Lower.T3Bh9.s156
  · exact TSPShards.Lower.T3Bh9.s157
  · exact TSPShards.Lower.T3Bh9.s158
  · exact TSPShards.Lower.T3Bh9.s159
  · exact TSPShards.Lower.T3Bh9.s160
  · exact TSPShards.Lower.T3Bh9.s161
  · exact TSPShards.Lower.T3Bh9.s162
  · exact TSPShards.Lower.T3Bh9.s163
  · exact TSPShards.Lower.T3Bh9.s164
  · exact TSPShards.Lower.T3Bh9.s165
  · exact TSPShards.Lower.T3Bh9.s166
  · exact TSPShards.Lower.T3Bh9.s167
  · exact TSPShards.Lower.T3Bh9.s168
  · exact TSPShards.Lower.T3Bh9.s169
  · exact TSPShards.Lower.T3Bh9.s170
  · exact TSPShards.Lower.T3Bh9.s171
  · exact TSPShards.Lower.T3Bh9.s172
  · exact TSPShards.Lower.T3Bh9.s173
  · exact TSPShards.Lower.T3Bh9.s174
  · exact TSPShards.Lower.T3Bh9.s175
  · exact TSPShards.Lower.T3Bh9.s176
  · exact TSPShards.Lower.T3Bh9.s177
  · exact TSPShards.Lower.T3Bh9.s178
  · exact TSPShards.Lower.T3Bh9.s179
  · exact TSPShards.Lower.T3Bh9.s180
  · exact TSPShards.Lower.T3Bh9.s181
  · exact TSPShards.Lower.T3Bh9.s182
  · exact TSPShards.Lower.T3Bh9.s183
  · exact TSPShards.Lower.T3Bh9.s184
  · exact TSPShards.Lower.T3Bh9.s185
  · exact TSPShards.Lower.T3Bh9.s186
  · exact TSPShards.Lower.T3Bh9.s187
  · exact TSPShards.Lower.T3Bh9.s188
  · exact TSPShards.Lower.T3Bh9.s189
  · exact TSPShards.Lower.T3Bh9.s190
  · exact TSPShards.Lower.T3Bh9.s191

set_option maxRecDepth 100000 in
/-- The T3 shards 192 to 253 of `m06656` pass. -/
theorem m06656_hT3_3 : ∀ k < 62, m06656PT3 (192 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.T3Bh9.s192
  · exact TSPShards.Lower.T3Bh9.s193
  · exact TSPShards.Lower.T3Bh9.s194
  · exact TSPShards.Lower.T3Bh9.s195
  · exact TSPShards.Lower.T3Bh9.s196
  · exact TSPShards.Lower.T3Bh9.s197
  · exact TSPShards.Lower.T3Bh9.s198
  · exact TSPShards.Lower.T3Bh9.s199
  · exact TSPShards.Lower.T3Bh9.s200
  · exact TSPShards.Lower.T3Bh9.s201
  · exact TSPShards.Lower.T3Bh9.s202
  · exact TSPShards.Lower.T3Bh9.s203
  · exact TSPShards.Lower.T3Bh9.s204
  · exact TSPShards.Lower.T3Bh9.s205
  · exact TSPShards.Lower.T3Bh9.s206
  · exact TSPShards.Lower.T3Bh9.s207
  · exact TSPShards.Lower.T3Bh9.s208
  · exact TSPShards.Lower.T3Bh9.s209
  · exact TSPShards.Lower.T3Bh9.s210
  · exact TSPShards.Lower.T3Bh9.s211
  · exact TSPShards.Lower.T3Bh9.s212
  · exact TSPShards.Lower.T3Bh9.s213
  · exact TSPShards.Lower.T3Bh9.s214
  · exact TSPShards.Lower.T3Bh9.s215
  · exact TSPShards.Lower.T3Bh9.s216
  · exact TSPShards.Lower.T3Bh9.s217
  · exact TSPShards.Lower.T3Bh9.s218
  · exact TSPShards.Lower.T3Bh9.s219
  · exact TSPShards.Lower.T3Bh9.s220
  · exact TSPShards.Lower.T3Bh9.s221
  · exact TSPShards.Lower.T3Bh9.s222
  · exact TSPShards.Lower.T3Bh9.s223
  · exact TSPShards.Lower.T3Bh9.s224
  · exact TSPShards.Lower.T3Bh9.s225
  · exact TSPShards.Lower.T3Bh9.s226
  · exact TSPShards.Lower.T3Bh9.s227
  · exact TSPShards.Lower.T3Bh9.s228
  · exact TSPShards.Lower.T3Bh9.s229
  · exact TSPShards.Lower.T3Bh9.s230
  · exact TSPShards.Lower.T3Bh9.s231
  · exact TSPShards.Lower.T3Bh9.s232
  · exact TSPShards.Lower.T3Bh9.s233
  · exact TSPShards.Lower.T3Bh9.s234
  · exact TSPShards.Lower.T3Bh9.s235
  · exact TSPShards.Lower.T3Bh9.s236
  · exact TSPShards.Lower.T3Bh9.s237
  · exact TSPShards.Lower.T3Bh9.s238
  · exact TSPShards.Lower.T3Bh9.s239
  · exact TSPShards.Lower.T3Bh9.s240
  · exact TSPShards.Lower.T3Bh9.s241
  · exact TSPShards.Lower.T3Bh9.s242
  · exact TSPShards.Lower.T3Bh9.s243
  · exact TSPShards.Lower.T3Bh9.s244
  · exact TSPShards.Lower.T3Bh9.s245
  · exact TSPShards.Lower.T3Bh9.s246
  · exact TSPShards.Lower.T3Bh9.s247
  · exact TSPShards.Lower.T3Bh9.s248
  · exact TSPShards.Lower.T3Bh9.s249
  · exact TSPShards.Lower.T3Bh9.s250
  · exact TSPShards.Lower.T3Bh9.s251
  · exact TSPShards.Lower.T3Bh9.s252
  · exact TSPShards.Lower.T3Bh9.s253

/-- The 254 T3 shards of `m06656` pass (the 4 chunks joined). -/
theorem m06656_hT3 : ∀ k < 254, m06656PT3 k := by
  have h1 := m06656_ltAdd (P := m06656PT3) (m := 64) (n := 64) m06656_hT3_0 m06656_hT3_1
  have h2 := m06656_ltAdd (P := m06656PT3) (m := 128) (n := 64) h1 m06656_hT3_2
  have h3 := m06656_ltAdd (P := m06656PT3) (m := 192) (n := 62) h2 m06656_hT3_3
  exact h3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The sum of the T3 bounds of `m06656` is at least `14543150104607383322329 / 10^25` (exact in
natural numbers). -/
theorem m06656_sumT3 :
    (14543150104607383322329 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 254, WP_N11.fval (m06656BT3 k) :=
  sum_fval_ge _ _ (fun _ => rfl) 254 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The T3 bound of `m06656` (Proposition 8.18 (`prop:cells3`)). -/
theorem m06656_T3 : ∃ C : T3Cells kappa0 c0, (14543150104607383322329 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    T3Cells_of_blocksFloatB ⟨9, 1/800, 1/2, 1/200, 1/25, 48⟩ 254 m06656CutT3 m06656BT3
      m06656CutT3_mono m06656_hT3
  exact ⟨C, le_trans m06656_sumT3 hC⟩

/-- Cuts of the A shards of `m06656` (Proposition 8.24 (`prop:gapcells`) with (8.15) on gap h =
2^-8). -/
def m06656CutsA : List ℕ :=
    [0, 52800, 54560, 56320, 58080, 59840, 61600, 63360, 65120, 66880, 68640, 70400, 72160, 73920,
     75680, 77440, 79200, 80960, 82720, 84480]

/-- The cut function of the A shards of `m06656`. -/
def m06656CutA (k : ℕ) : ℕ :=
  List.getD m06656CutsA k 84480

/-- Bounds of the A shards of `m06656`, as bit patterns of doubles. -/
def m06656BitsA : List UInt64 :=
    [4557717696696691356, 4534649852849075393, 4531638289234865517, 4528445985343226558,
     4525215250766420103, 4521728213166172211, 4517670006176801136, 4513452863975881393,
     4509053108277985927, 4504465704380310312, 4499703940114467899, 4494781699538544007,
     4489287969542686565, 4483424904035135189, 4477555531408003642, 4470823806611900613,
     4463189978743282401, 4454531049270955375, 4438260302844853521]

/-- The bounds of the A shards of `m06656` as doubles. -/
def m06656BA (k : ℕ) : Float :=
  Float.ofBits (List.getD m06656BitsA k 0)

/-- The cuts of the A shards of `m06656` are monotone. -/
theorem m06656CutA_mono : Monotone m06656CutA :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

/-- The check of shard `k` of the A shards of `m06656`. -/
def m06656PA (k : ℕ) : Prop :=
  TSPCheck.GapFast.blockLevelsFloat ⟨4, 40, 44, 48, 8, 20, 30, [(10, 32), (9, 48), (8, 119)]⟩
    (m06656CutA k) (m06656CutA (k + 1)) 0
    (TSPCheck.Gap.nlev ⟨4, 40, 44, 48, 8, 20, 30, [(10, 32), (9, 48), (8, 119)]⟩) (m06656BA k) =
    true

/-- The 19 A shards of `m06656` pass. -/
theorem m06656_hA : ∀ k < 19, m06656PA k := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.Ah8.s00
  · exact TSPShards.Lower.Ah8.s01
  · exact TSPShards.Lower.Ah8.s02
  · exact TSPShards.Lower.Ah8.s03
  · exact TSPShards.Lower.Ah8.s04
  · exact TSPShards.Lower.Ah8.s05
  · exact TSPShards.Lower.Ah8.s06
  · exact TSPShards.Lower.Ah8.s07
  · exact TSPShards.Lower.Ah8.s08
  · exact TSPShards.Lower.Ah8.s09
  · exact TSPShards.Lower.Ah8.s10
  · exact TSPShards.Lower.Ah8.s11
  · exact TSPShards.Lower.Ah8.s12
  · exact TSPShards.Lower.Ah8.s13
  · exact TSPShards.Lower.Ah8.s14
  · exact TSPShards.Lower.Ah8.s15
  · exact TSPShards.Lower.Ah8.s16
  · exact TSPShards.Lower.Ah8.s17
  · exact TSPShards.Lower.Ah8.s18

/-- The sum of the A bounds of `m06656` is at least `5335714838457605368529 / 10^25` (exact in
natural numbers). -/
theorem m06656_sumA :
    (5335714838457605368529 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 19, WP_N11.fval (m06656BA k) :=
  sum_fval_ge _ _ (fun _ => rfl) 19 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The A bound of `m06656` (Proposition 8.24 (`prop:gapcells`) with (8.15)). -/
theorem m06656_A : ∃ C : GapData kappa0 c0, (5335714838457605368529 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    GapData_of_fastBlocksFloat ⟨4, 40, 44, 48, 8, 20, 30, [(10, 32), (9, 48), (8, 119)]⟩ 19
      m06656CutA m06656BA m06656CutA_mono m06656_hA
  exact ⟨C, le_trans m06656_sumA hC⟩

set_option maxRecDepth 100000 in
/-- Cuts of the M shards of `m06656` (Proposition 8.32 (`prop:Mcells`) on M h = 2^-6, 60 levels, θ =
0.005, bins 8 to 50). -/
def m06656CutsM : List ℕ :=
    [0, 4, 7, 10, 13, 16, 19, 22, 25, 28, 31, 34, 38, 43, 51, 130, 133, 136, 139, 142, 145, 148,
     151, 154, 157, 160, 163, 167, 172, 181, 258, 261, 264, 267, 270, 273, 276, 279, 282, 285, 288,
     291, 295, 300, 308, 385, 388, 391, 394, 397, 400, 403, 406, 409, 412, 415, 418, 422, 427, 434,
     512, 515, 518, 521, 524, 527, 530, 533, 536, 539, 542, 545, 548, 552, 557, 565, 640, 643, 646,
     649, 652, 655, 658, 661, 664, 667, 670, 673, 676, 680, 685, 692, 703, 771, 774, 777, 780, 783,
     786, 789, 792, 795, 798, 801, 804, 808, 813, 819, 828, 898, 901, 904, 907, 910, 913, 916, 919,
     922, 925, 928, 931, 934, 938, 943, 950, 958, 1026, 1029, 1032, 1035, 1038, 1041, 1044, 1047,
     1050, 1053, 1056, 1059, 1062, 1066, 1071, 1077, 1084, 1153, 1156, 1159, 1162, 1165, 1168, 1171,
     1174, 1177, 1180, 1183, 1186, 1189, 1192, 1196, 1201, 1207, 1213, 1281, 1284, 1287, 1290, 1293,
     1296, 1299, 1302, 1305, 1308, 1311, 1314, 1317, 1320, 1324, 1329, 1334, 1340, 1349, 1411, 1414,
     1417, 1420, 1423, 1426, 1429, 1432, 1435, 1438, 1441, 1444, 1447, 1451, 1455, 1460, 1465, 1471,
     1535, 1538, 1541, 1544, 1547, 1550, 1553, 1556, 1559, 1562, 1565, 1568, 1571, 1574, 1578, 1582,
     1587, 1592, 1598, 1661, 1664, 1667, 1670, 1673, 1676, 1679, 1682, 1684, 1686, 1688, 1691, 1694,
     1697, 1700, 1703, 1707, 1711, 1715, 1720, 1726, 1787, 1790, 1793, 1796, 1799, 1802, 1805, 1808,
     1810, 1812, 1814, 1816, 1819, 1822, 1825, 1828, 1832, 1836, 1840, 1844, 1849, 1858, 1915, 1918,
     1921, 1924, 1927, 1930, 1933, 1935, 1937, 1939, 1941, 1944, 1947, 1950, 1953, 1956, 1960, 1964,
     1968, 1972, 1977, 2038, 2041, 2044, 2047, 2050, 2053, 2056, 2058, 2060, 2062, 2064, 2066, 2069,
     2072, 2075, 2078, 2081, 2085, 2089, 2093, 2097, 2102, 2110, 2165, 2168, 2171, 2174, 2177, 2180,
     2182, 2184, 2186, 2188, 2190, 2193, 2196, 2199, 2202, 2205, 2208, 2212, 2216, 2220, 2225, 2231,
     2287, 2290, 2293, 2296, 2299, 2302, 2305, 2307, 2309, 2311, 2313, 2316, 2319, 2322, 2325, 2328,
     2331, 2335, 2339, 2343, 2347, 2352, 2359, 2412, 2415, 2418, 2421, 2424, 2427, 2429, 2431, 2433,
     2435, 2438, 2441, 2444, 2447, 2450, 2453, 2456, 2460, 2464, 2468, 2473, 2478, 2532, 2535, 2538,
     2541, 2544, 2547, 2550, 2553, 2556, 2559, 2562, 2565, 2568, 2571, 2574, 2577, 2581, 2585, 2589,
     2593, 2598, 2604, 2655, 2658, 2661, 2664, 2667, 2670, 2673, 2676, 2679, 2682, 2685, 2688, 2691,
     2694, 2697, 2700, 2704, 2708, 2712, 2717, 2722, 2728, 2778, 2781, 2784, 2787, 2790, 2793, 2796,
     2799, 2802, 2805, 2808, 2811, 2814, 2817, 2820, 2824, 2828, 2832, 2836, 2841, 2846, 2896, 2899,
     2902, 2905, 2908, 2911, 2914, 2917, 2920, 2923, 2926, 2929, 2932, 2935, 2938, 2942, 2946, 2950,
     2954, 2958, 2963, 2968, 3016, 3019, 3022, 3025, 3028, 3031, 3034, 3037, 3040, 3043, 3046, 3049,
     3052, 3055, 3058, 3062, 3066, 3070, 3074, 3079, 3084, 3089, 3136, 3139, 3142, 3145, 3148, 3151,
     3154, 3157, 3160, 3163, 3166, 3169, 3172, 3175, 3179, 3183, 3187, 3191, 3195, 3200, 3205, 3211,
     3255, 3258, 3261, 3264, 3267, 3270, 3273, 3276, 3279, 3282, 3285, 3288, 3291, 3294, 3298, 3302,
     3306, 3310, 3315, 3320, 3325, 3331, 3373, 3376, 3379, 3382, 3385, 3388, 3391, 3394, 3397, 3400,
     3403, 3406, 3409, 3413, 3417, 3421, 3425, 3430, 3435, 3440, 3445, 3454, 3491, 3494, 3497, 3500,
     3503, 3506, 3509, 3512, 3515, 3518, 3521, 3524, 3528, 3532, 3536, 3541, 3546, 3551, 3556, 3561,
     3569, 3606, 3609, 3612, 3615, 3618, 3621, 3624, 3627, 3630, 3633, 3636, 3640, 3644, 3648, 3652,
     3657, 3662, 3667, 3672, 3678, 3718, 3721, 3724, 3727, 3730, 3733, 3736, 3739, 3742, 3745, 3748,
     3752, 3756, 3760, 3765, 3770, 3775, 3780, 3785, 3791, 3801, 3835, 3838, 3841, 3844, 3847, 3850,
     3853, 3856, 3860, 3864, 3868, 3872, 3877, 3882, 3887, 3892, 3898, 3904, 3915, 3947, 3950, 3953,
     3956, 3959, 3962, 3965, 3969, 3973, 3977, 3981, 3986, 3991, 3996, 4002, 4008, 4014, 4023, 4059,
     4063, 4066, 4069, 4072, 4076, 4080, 4084, 4088, 4092, 4097, 4102, 4108, 4114, 4120, 4127, 4166,
     4170, 4174, 4178, 4182, 4186, 4190, 4194, 4198, 4203, 4208, 4213, 4219, 4225, 4232, 4240, 4278,
     4282, 4286, 4290, 4294, 4298, 4302, 4306, 4311, 4316, 4322, 4328, 4335, 4342, 4352, 4387, 4391,
     4395, 4399, 4403, 4407, 4412, 4417, 4422, 4428, 4434, 4441, 4449, 4461, 4493, 4497, 4501, 4505,
     4509, 4513, 4518, 4523, 4529, 4535, 4542, 4550, 4559, 4597, 4601, 4605, 4609, 4613, 4618, 4623,
     4628, 4634, 4640, 4647, 4655, 4665, 4702, 4707, 4712, 4717, 4722, 4727, 4733, 4739, 4746, 4754,
     4764, 4803, 4808, 4813, 4818, 4823, 4829, 4835, 4842, 4850, 4859, 4872, 4906, 4911, 4916, 4922,
     4928, 4935, 4942, 4950, 4960, 5000, 5005, 5010, 5016, 5022, 5029, 5036, 5044, 5054, 5068, 5102,
     5108, 5114, 5121, 5128, 5136, 5145, 5157, 5196, 5202, 5208, 5215, 5223, 5232, 5242, 5256, 5292,
     5299, 5306, 5314, 5323, 5334, 5349, 5384, 5391, 5399, 5408, 5418, 5431, 5471, 5479, 5487, 5497,
     5508, 5522, 5561, 5570, 5580, 5592, 5607, 5647, 5657, 5668, 5682, 5703, 5735, 5747, 5762, 5786,
     5817, 5831, 5849, 5889, 5904, 5923, 5965, 5982, 6007, 6046, 6071, 6115, 6147, 6192, 6244, 6301,
     6374, 6528]

/-- The cut function of the M shards of `m06656`. -/
def m06656CutM (k : ℕ) : ℕ :=
  List.getD m06656CutsM k 6528

set_option maxRecDepth 100000 in
/-- Bounds of the M shards of `m06656`, as bit patterns of doubles. -/
def m06656BitsM : List UInt64 :=
    [4513460933037964473, 4514891239898944147, 4517360071946442201, 4518543381838872882,
     4519342365003063007, 4519723659283768643, 4519770370009627685, 4519594444062913107,
     4519272485984405455, 4518838044500132317, 4518303598075007842, 4519225288899668244,
     4519105489323467838, 4518723965266735737, 4513887402759807463, 4513230636972901723,
     4515790781706807964, 4517786525210024410, 4518857198253406823, 4519517120985460320,
     4519777693685195164, 4519741542122738007, 4519513732387700492, 4519154774294518357,
     4518689566743129071, 4518128754246894013, 4518963047456830220, 4518756684913531319,
     4518617662550881041, 4512800374288170497, 4513219817844132355, 4515780769491093384,
     4517782147707567760, 4518857552962804326, 4519523984986356741, 4519790941756813131,
     4519761151634403234, 4519538729258215370, 4519185460937351160, 4518727685125116746,
     4518175479185205312, 4519040150074830748, 4518884296351557243, 4518538310488782841,
     4513290612956178384, 4512371523922703753, 4514856837693729359, 4517345409031306531,
     4518539329791482175, 4519357259964985026, 4519759521274436031, 4519822850841767569,
     4519664234382400064, 4519359136237344043, 4518944610279777762, 4518434353238639132,
     4519442296941807406, 4519464250030205403, 4518948398418791734, 4516224545814763941,
     4510539659747877667, 4513941020017492508, 4516604769986608885, 4518151149473346372,
     4519124531437415809, 4519680360685113547, 4519860889118602887, 4519778392701992025,
     4519528494891593568, 4519160815408746364, 4518695177801846358, 4518143667053712827,
     4519020903917959508, 4518947804754465884, 4519026846631936837, 4514756784450816141,
     4510398841928087453, 4513912084403310017, 4516577108653961525, 4518143446771015668,
     4519129934503716738, 4519701172273967243, 4519898833004389366, 4519831961595295336,
     4519595633141185040, 4519243201193856063, 4518795579237784448, 4518265593425477268,
     4519222268801267126, 4519279911595195676, 4519101805021284628, 4517725951075453743,
     4510385664397371986, 4513876466924915628, 4516540908626891715, 4518135272028274782,
     4519123896453796316, 4519720313485462811, 4519940302410518213, 4519892763404178196,
     4519674888932756113, 4519341313261300833, 4518914818855084480, 4518409653897112866,
     4519461904332836593, 4519672549153468119, 4519004653694322365, 4519265698752568646,
     4510130363409305271, 4513021782367829729, 4515521423167119468, 4517685632595293466,
     4518833017198259400, 4519591173953600106, 4519947862432158949, 4519993949269604033,
     4519845943843103561, 4519568375206013406, 4519194998318583852, 4518741734975268767,
     4518228013717637641, 4519242816690518054, 4519520539069483779, 4520152287569889698,
     4518301774386204264, 4507720843098177770, 0, 0, 0, 0, 0, 4520064369819352445,
     4520142204346786253, 4520015066518533764, 4519758350771351206, 4519407488481839885,
     4518980580224357687, 4518497994514265198, 4519662474907045246, 4520158397779493048,
     4520176704878746642, 4519801354395811967, 4509068968946602782, 0, 0, 0, 0, 0,
     4520012024710141619, 4520212843709152938, 4520171001873335245, 4519978142944334826,
     4519684294720970698, 4519313886802918888, 4518885177696147756, 4518421541900353243,
     4519635207871042207, 4520335287903076899, 4520882713931113033, 4518734124621043010,
     4505848506608997048, 4511884390379174345, 0, 0, 0, 4519467821223759817, 4520047915518782421,
     4520285116709050903, 4520273933599133090, 4520109964226198341, 4519846691841651909,
     4519510859992966527, 4519121928003801897, 4518705217146975690, 4520090972442376380,
     4521067815311935680, 4520415095347927463, 4520314482785001930, 4509937690277499363,
     4511459344689860454, 4514361582074006159, 0, 0, 4519462296370054024, 4520085956041479043,
     4520360758501094486, 4520382497258233442, 4520251357062914943, 4520020364081569466,
     4519720904926427618, 4519372396630215531, 4519002489395693223, 4520566871094539945,
     4520011544661159014, 4521396181837356039, 4520477905555019846, 4515829204007403556,
     4503910812806453540, 4512725963890340152, 4515121893052412560, 0, 4518783679680882416,
     4519724347378213255, 4520263930567512107, 4520481078369824540, 4520477444680554121,
     4520340715160337693, 4520119033278471957, 4519839268137089806, 4519523146876641392,
     4519196617550093680, 4520926139796892153, 4520507347506537317, 4521864659224531773,
     4520677592034390166, 4513843847743989781, 4501251023295366445, 4512650881058538674,
     4514995757730105150, 4517459392086549934, 4518744620906077952, 4519728024950757804,
     4520314211713529333, 4520573372962188329, 4517944764668049963, 4517915418030497938,
     4517855079572674521, 4520315641417213711, 4520072869130516963, 4519796883178830451,
     4519520647033694913, 4519260580666780409, 4521169331007550009, 4520961762967792255,
     4520487267990623949, 4519386263009162331, 4508693348593376752, 4496364077033652316,
     4512514271902021120, 4514857066742393600, 4517361505697827398, 4518700526402547568,
     4519726203486279134, 4520357110465577775, 4520659633258030173, 4518026171700765646,
     4518011988241501241, 4517966636530496129, 4517897674857504924, 4520377911444775907,
     4520149010937624164, 4519909112126979649, 4519691339674337826, 4521701836851445341,
     4521571308298602077, 4521201434977145547, 4519589468895179519, 4514865453007078842,
     4500559855241128211, 4509011608018111767, 4513879856622386576, 4516552082714193558,
     4518213934480371413, 4519384566104186726, 4520208849181339409, 4520663948368332283,
     4518088543975171344, 4518110724937572558, 4518094319915441160, 4518050856242829221,
     4520648144374797251, 4520463660268639577, 4520263646346469475, 4520080623663836415,
     4519920415451894945, 4521909160913286053, 4521812773682123429, 4521034799227212744,
     4518073148877532374, 4509844180907274944, 4495473086730738695, 4511516108014916931,
     4514569599472595173, 4517200123756872600, 4518581507881118672, 4519681785569447399,
     4520428534190326779, 4518056696244096676, 4518153718556863042, 4518191384809805071,
     4518191306372783087, 4518160768632672807, 4520839162287900598, 4520687243176238359,
     4520522750049421905, 4520376467055144180, 4520258234665009321, 4522158925973319164,
     4522031324497598103, 4521313432087138419, 4518315598599401519, 4510235728155101530,
     4496749518266685519, 4510707732485403646, 4514417391142491012, 4517109358380738607,
     4518512985920051882, 4519649123343430837, 4520437794280416051, 4518095543255492180,
     4518211455517222510, 4518266728849120805, 4518278427805753380, 4518262135354448798,
     4521014922763932645, 4520893440749455902, 4520765105265789649, 4520649828577010189,
     4520572603647810235, 4520503467211382158, 4522284798713306185, 4521829799753126088,
     4519443408302343305, 4513738529185837664, 4500387230144104970, 4494111014255691360,
     4512786763699721740, 4515054413281856053, 4517496819471129458, 4518841085127851517,
     4519916133000978001, 4520640070466731836, 4518202431130345455, 4518300118653951907,
     4518346752489050167, 4518356272494627158, 4521195675579115470, 4521112425991419749,
     4521014530182632001, 4520920029853951962, 4520848371756786792, 4520811683267589381,
     4522509120333502188, 4522153292215078424, 4520512079602174516, 4515946604461319570,
     4505971446492197368, 4493786822209354007, 4508924535701713075, 4514058052877569685,
     4516659365881721435, 4518316161276108173, 4519532571494075618, 4520423086802831039,
     4518140859440588471, 4518290503886267364, 4518380577621277183, 4518418024609752505,
     4521330901926982244, 4521286724733446748, 4521214696487197721, 4521146590664810190,
     4521092670055075436, 4521068254683714628, 4521009718165665679, 4522526054752617982,
     4521818558983181869, 4518770508340110833, 4512077988118395027, 4499245705005441330,
     4487001006352488049, 4511294901938910846, 4514656965674125589, 4517257378207541874,
     4518641812153835024, 4519801783916660704, 4520622574120789561, 4521105994101889984,
     4521338978402306669, 4521420474718698283, 4521415972531455917, 4521374757946889196,
     4521328798735145470, 4521291370106040248, 4521277939846225361, 4521239968856430066,
     4522686892523638448, 4522085427649971767, 4519799327780459017, 4514136546969174458,
     4504557358827498987, 4493312370592932693, 4493599885403281423, 4513028088751278665,
     4515307590896368531, 4517596351016377941, 4518948762226011432, 4520045871959928891,
     4520790094491200066, 4521215524210659835, 4521422907997424491, 4521492749993559562,
     4521496458855756774, 4521472569648248482, 4521449896408024122, 4521427735593309994,
     4521405784879064700, 4521335042818099443, 4522672296643780783, 4521855042008291148,
     4518894952578218894, 4513163415650645312, 4500337447917949619, 4490370877391661616,
     4509069719322625394, 4514276436156505055, 4516868634362006048, 4518388687999385713,
     4519599695881321116, 4520517984723597857, 4521073216823135298, 4521376696991244045,
     4521509169131405884, 4521554960322857289, 4521555691975515905, 4521545151833379752,
     4521543487337791671, 4521532805085403174, 4521484876763581214, 4522820051876388238,
     4522151563722151579, 4519894943700223057, 4514922393177470561, 4505599238068818829,
     4494764148099731431, 4485137202336467352, 4511359966016677479, 4514834794775201221,
     4517308517016706615, 4518681762283082928, 4519840954344807601, 4520648485743089897,
     4521154635420161303, 4521416938799192268, 4521542403105930489, 4521587417809684063,
     4521601719322588448, 4521607632616073656, 4521616915763350274, 4521598431368883668,
     4522998785497925355, 4522572636972323298, 4521489519751491186, 4518020990294482792,
     4510939616395022085, 4501539971003433796, 4492036174332092250, 4481926812754822324,
     4509981884817640074, 4514581406898626644, 4517137017206245140, 4518536625144864143,
     4519677061293106666, 4520546843610899830, 4521071566328837699, 4521376618325414674,
     4521520270369164782, 4521586673762560905, 4521615401802136076, 4521626759205694520,
     4521632989244364832, 4521627034130345482, 4523010368417109422, 4522551682068213681,
     4521417464719819002, 4518076727692078713, 4512485735039141591, 4499998345503733268,
     4491591219535466887, 4481797725579092169, 4512253009862608463, 4515107687831757231,
     4517451858215277945, 4518740176323950058, 4519858911696855329, 4520611343351940102,
     4521104619325713519, 4521366131860097373, 4521501713771170223, 4521570985349504115,
     4521610226120517273, 4521628236848797874, 4521632149031967915, 4523082654398245288,
     4522804481661029851, 4522076075375785151, 4519826265927480866, 4515694272015262027,
     4508002775374620884, 4496655516813272093, 4490427892303171294, 4493665900648029285,
     4513394298842647157, 4515661815740526229, 4517693730343687581, 4518968840314651240,
     4519948600401377937, 4520665076279644589, 4521087824502194397, 4521327732308994275,
     4521456946465396152, 4521530006037314085, 4521575918411060426, 4521611021452953911,
     4521598271553463816, 4523001881440639851, 4522617645985020508, 4521738561602800741,
     4519006237603519475, 4514917633560183829, 4503848755340585569, 4494971324589491450,
     4488133962345026762, 4502917702867136209, 4513845715711703627, 4516133712487257289,
     4517929528985473329, 4519087163166082683, 4520035582917111152, 4520653169351642237,
     4521038857854590346, 4521264973760725160, 4521388424522193534, 4521459332657655688,
     4521512186267536237, 4521540036424777175, 4523020287421845563, 4522785499487626777,
     4522170019018202289, 4520414669301381969, 4518110631403878881, 4509178593423548345,
     4498606046650083987, 4492160971408576660, 4483760742618978763, 4511013624460523443,
     4514993253529756121, 4517262931107708832, 4518504410957152698, 4519520951964752659,
     4520255231765991766, 4520748680160741024, 4521051341896431990, 4521218783761017994,
     4521317833006846821, 4521382458034316173, 4521420013250931855, 4522962016054461706,
     4522774074073025466, 4522258517844128397, 4522109141252100526, 4518158689435798650,
     4509815097314060654, 4499429584492854541, 4493251602960269777, 4486002289093167303,
     4509217826319157591, 4514656834764487150, 4516965698475161522, 4518248136535746416,
     4519247837491650080, 4520015027659886742, 4520544558141627789, 4520861739371844653,
     4521050918339033639, 4521165625331604028, 4521235997895703270, 4522889193901800714,
     4522831782218488056, 4522568056741369303, 4521940706765838212, 4521636813636222228,
     4517327386684411427, 4508613585982592880, 4498862869066507386, 4493741520396269852,
     4482749232720431968, 4511123204097977234, 4515011377305716055, 4517205262738668948,
     4518306917388682780, 4519265945227396452, 4519966141654685154, 4520430663061332785,
     4520723669617242008, 4520902975786684021, 4521013913068534983, 4522762357245270538,
     4522758684527385808, 4522604066414359668, 4523329044539075515, 4521917898974753807,
     4518250314199581659, 4511236324942460602, 4501127192350787851, 4495603190206134059,
     4487027415112980496, 4512786239672641092, 4515333439596495792, 4517291158629251407,
     4518362865241432663, 4519231126855383113, 4519859380110161106, 4520287214594157873,
     4520559814209797616, 4522538211182972467, 4522616679780581929, 4522632554150862743,
     4522517390373608449, 4523337728766206291, 4522116819801947405, 4519029642391778072,
     4513628525370821095, 4504364661764510622, 4496252499841538118, 4488611878002313574,
     4510712431948054545, 4514886926108148548, 4516964871813726690, 4518055254247779946,
     4518904331816453977, 4519551010558218312, 4520002994065142911, 4522261035987144448,
     4522404749379963006, 4522474659155755676, 4522462369438089159, 4523538169705070716,
     4522761200532022407, 4521076394582299835, 4518139268492781091, 4509264517606820779,
     4499426542120949222, 4493635592027387335, 4512320785762690014, 4517489695115465861,
     4517403989172674550, 4518297883358821919, 4519021984042765458, 4521786732854230747,
     4522071254689370396, 4522228463695786617, 4522305531823518519, 4522290176296740064,
     4523324204514489057, 4522557627925601907, 4521863610430912882, 4517458032126955544,
     4508522102502119164, 4499515007013553268, 4491217732113059567, 4513212138245075595,
     4517555017840581087, 4519153081996344194, 4520535265676398326, 4521513059529985968,
     4521865891211267243, 4522036988086761653, 4522118084384559873, 4523331904180466329,
     4522987081262891475, 4522143118530122947, 4521158957100476040, 4516660878002013446,
     4508123926470982413, 4498542183283390818, 4507037471459627573, 4516559786522070686,
     4518313169403929447, 4519797193537679826, 4520860945666521446, 4521548717088833360,
     4521794736900223355, 4521903724204688621, 4523108557033140549, 4522851869591431355,
     4523034445057749537, 4520960375107772413, 4517400481735574838, 4506943294615222676,
     4498876303516914577, 4512258626031024665, 4517208436810438881, 4518640308097701444,
     4519880532185895751, 4520764893733684109, 4521335455767259089, 4522791235750999467,
     4522858436455235498, 4522672985478713996, 4522984586645288991, 4521329104787697654,
     4518247922443069519, 4510023423636726720, 4499631389826928961, 4509485308629454193,
     4516595491742082920, 4518161700783634594, 4519369530995189422, 4520271728738736003,
     4520858143671713239, 4522507083374246234, 4522585266983999942, 4523414336085795487,
     4522535885277016355, 4521510233364041179, 4517358838057053559, 4506011175459399312,
     4497442473798609420, 4515175804677332112, 4517388047739659761, 4518582754286795466,
     4519566390656209583, 4521913651516451388, 4522208962303072135, 4522297880673568736,
     4523088548316084015, 4522268819400771342, 4521244702931561892, 4517581947946448686,
     4507450658383587267, 4508057832952027199, 4517542193614448019, 4519273292876054932,
     4520765651934230807, 4521675770109698485, 4521938642255284883, 4522954515635507128,
     4522576772143915097, 4522284383493097648, 4520091107732833757, 4514085338146372828,
     4504544476873759729, 4517074639018459366, 4518669487505757996, 4520111750876800801,
     4521092586400044633, 4522546360540924842, 4522570856367336790, 4522914572650223369,
     4522128462155150410, 4518798374378314561, 4509703536060110800, 4513985661161352268,
     4517795079566477615, 4519218429768002583, 4521753519423193713, 4522165661174691651,
     4523041766139367259, 4522431319081731987, 4521675661900447011, 4518553616691522480,
     4508015022836957328, 4513784763553207484, 4517536725313428393, 4520190631584165558,
     4521468516584619772, 4522638877684607433, 4522475486458867058, 4522243925256537383,
     4520886474807882762, 4513780601384449934, 4512009843624150705, 4518042717418395512,
     4519687114776596279, 4521946026251290328, 4522221396907961572, 4522576647006144125,
     4521877175370442520, 4519176742124082839, 4509480572623926745, 4517190567681660144,
     4518702861883352441, 4521210315090068602, 4522448373735916885, 4522734737204205967,
     4521816815209697998, 4518274998682144192, 4512530428592605456, 4518257062316216290,
     4519952504571751805, 4521896326986688319, 4522424949743538951, 4522253739189077155,
     4519095202466075434, 4511960076334989815, 4517800624026849946, 4520340272946292762,
     4522025215107475333, 4522211980266795155, 4521788643629298535, 4514501649179781890,
     4517302131264834417, 4519221095428270055, 4521961493153767891, 4522150240030041244,
     4521413607354244923, 4514470722343316884, 4518095568735343677, 4520728471325027234,
     4522245845734597149, 4521934096655867156, 4516928245914082203, 4518365957534476794,
     4520779357677064124, 4522116224313388959, 4520408782839094292, 4516058673561369444,
     4519967766074662055, 4521912330980005461, 4520577008908148496, 4516559272928287957,
     4520326905134494246, 4521639387715156296, 4517568033604613149, 4519011655841923163,
     4521283154360902074, 4518325382857918553, 4518918018769356899, 4520993600373242931,
     4517342458319907129, 4520408359490880598, 4517886605596753390, 4519996970407066757,
     4517932496332075781, 4518345897980004594, 4518150887855787258, 4517936515955073000,
     4514861567251064546]

/-- The bounds of the M shards of `m06656` as doubles. -/
def m06656BM (k : ℕ) : Float :=
  Float.ofBits (List.getD m06656BitsM k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The cuts of the M shards of `m06656` are monotone. -/
theorem m06656CutM_mono : Monotone m06656CutM :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

/-- The check of shard `k` of the M shards of `m06656`. -/
def m06656PM (k : ℕ) : Prop :=
  TSPCheck.Mbar.rangeQuickCut ⟨6, 3, 1/200, 60, 1/200, 50⟩ 8 (m06656CutM k) (m06656CutM (k + 1))
    (m06656BM k) = true

set_option maxRecDepth 100000 in
/-- The M shards 0 to 63 of `m06656` pass. -/
theorem m06656_hM_0 : ∀ k < 64, m06656PM k := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s000
  · exact TSPShards.Lower.MQh6.s001
  · exact TSPShards.Lower.MQh6.s002
  · exact TSPShards.Lower.MQh6.s003
  · exact TSPShards.Lower.MQh6.s004
  · exact TSPShards.Lower.MQh6.s005
  · exact TSPShards.Lower.MQh6.s006
  · exact TSPShards.Lower.MQh6.s007
  · exact TSPShards.Lower.MQh6.s008
  · exact TSPShards.Lower.MQh6.s009
  · exact TSPShards.Lower.MQh6.s010
  · exact TSPShards.Lower.MQh6.s011
  · exact TSPShards.Lower.MQh6.s012
  · exact TSPShards.Lower.MQh6.s013
  · exact TSPShards.Lower.MQh6.s014
  · exact TSPShards.Lower.MQh6.s015
  · exact TSPShards.Lower.MQh6.s016
  · exact TSPShards.Lower.MQh6.s017
  · exact TSPShards.Lower.MQh6.s018
  · exact TSPShards.Lower.MQh6.s019
  · exact TSPShards.Lower.MQh6.s020
  · exact TSPShards.Lower.MQh6.s021
  · exact TSPShards.Lower.MQh6.s022
  · exact TSPShards.Lower.MQh6.s023
  · exact TSPShards.Lower.MQh6.s024
  · exact TSPShards.Lower.MQh6.s025
  · exact TSPShards.Lower.MQh6.s026
  · exact TSPShards.Lower.MQh6.s027
  · exact TSPShards.Lower.MQh6.s028
  · exact TSPShards.Lower.MQh6.s029
  · exact TSPShards.Lower.MQh6.s030
  · exact TSPShards.Lower.MQh6.s031
  · exact TSPShards.Lower.MQh6.s032
  · exact TSPShards.Lower.MQh6.s033
  · exact TSPShards.Lower.MQh6.s034
  · exact TSPShards.Lower.MQh6.s035
  · exact TSPShards.Lower.MQh6.s036
  · exact TSPShards.Lower.MQh6.s037
  · exact TSPShards.Lower.MQh6.s038
  · exact TSPShards.Lower.MQh6.s039
  · exact TSPShards.Lower.MQh6.s040
  · exact TSPShards.Lower.MQh6.s041
  · exact TSPShards.Lower.MQh6.s042
  · exact TSPShards.Lower.MQh6.s043
  · exact TSPShards.Lower.MQh6.s044
  · exact TSPShards.Lower.MQh6.s045
  · exact TSPShards.Lower.MQh6.s046
  · exact TSPShards.Lower.MQh6.s047
  · exact TSPShards.Lower.MQh6.s048
  · exact TSPShards.Lower.MQh6.s049
  · exact TSPShards.Lower.MQh6.s050
  · exact TSPShards.Lower.MQh6.s051
  · exact TSPShards.Lower.MQh6.s052
  · exact TSPShards.Lower.MQh6.s053
  · exact TSPShards.Lower.MQh6.s054
  · exact TSPShards.Lower.MQh6.s055
  · exact TSPShards.Lower.MQh6.s056
  · exact TSPShards.Lower.MQh6.s057
  · exact TSPShards.Lower.MQh6.s058
  · exact TSPShards.Lower.MQh6.s059
  · exact TSPShards.Lower.MQh6.s060
  · exact TSPShards.Lower.MQh6.s061
  · exact TSPShards.Lower.MQh6.s062
  · exact TSPShards.Lower.MQh6.s063

set_option maxRecDepth 100000 in
/-- The M shards 64 to 127 of `m06656` pass. -/
theorem m06656_hM_1 : ∀ k < 64, m06656PM (64 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s064
  · exact TSPShards.Lower.MQh6.s065
  · exact TSPShards.Lower.MQh6.s066
  · exact TSPShards.Lower.MQh6.s067
  · exact TSPShards.Lower.MQh6.s068
  · exact TSPShards.Lower.MQh6.s069
  · exact TSPShards.Lower.MQh6.s070
  · exact TSPShards.Lower.MQh6.s071
  · exact TSPShards.Lower.MQh6.s072
  · exact TSPShards.Lower.MQh6.s073
  · exact TSPShards.Lower.MQh6.s074
  · exact TSPShards.Lower.MQh6.s075
  · exact TSPShards.Lower.MQh6.s076
  · exact TSPShards.Lower.MQh6.s077
  · exact TSPShards.Lower.MQh6.s078
  · exact TSPShards.Lower.MQh6.s079
  · exact TSPShards.Lower.MQh6.s080
  · exact TSPShards.Lower.MQh6.s081
  · exact TSPShards.Lower.MQh6.s082
  · exact TSPShards.Lower.MQh6.s083
  · exact TSPShards.Lower.MQh6.s084
  · exact TSPShards.Lower.MQh6.s085
  · exact TSPShards.Lower.MQh6.s086
  · exact TSPShards.Lower.MQh6.s087
  · exact TSPShards.Lower.MQh6.s088
  · exact TSPShards.Lower.MQh6.s089
  · exact TSPShards.Lower.MQh6.s090
  · exact TSPShards.Lower.MQh6.s091
  · exact TSPShards.Lower.MQh6.s092
  · exact TSPShards.Lower.MQh6.s093
  · exact TSPShards.Lower.MQh6.s094
  · exact TSPShards.Lower.MQh6.s095
  · exact TSPShards.Lower.MQh6.s096
  · exact TSPShards.Lower.MQh6.s097
  · exact TSPShards.Lower.MQh6.s098
  · exact TSPShards.Lower.MQh6.s099
  · exact TSPShards.Lower.MQh6.s100
  · exact TSPShards.Lower.MQh6.s101
  · exact TSPShards.Lower.MQh6.s102
  · exact TSPShards.Lower.MQh6.s103
  · exact TSPShards.Lower.MQh6.s104
  · exact TSPShards.Lower.MQh6.s105
  · exact TSPShards.Lower.MQh6.s106
  · exact TSPShards.Lower.MQh6.s107
  · exact TSPShards.Lower.MQh6.s108
  · exact TSPShards.Lower.MQh6.s109
  · exact TSPShards.Lower.MQh6.s110
  · exact TSPShards.Lower.MQh6.s111
  · exact TSPShards.Lower.MQh6.s112
  · exact TSPShards.Lower.MQh6.s113
  · exact TSPShards.Lower.MQh6.s114
  · exact TSPShards.Lower.MQh6.s115
  · exact TSPShards.Lower.MQh6.s116
  · exact TSPShards.Lower.MQh6.s117
  · exact TSPShards.Lower.MQh6.s118
  · exact TSPShards.Lower.MQh6.s119
  · exact TSPShards.Lower.MQh6.s120
  · exact TSPShards.Lower.MQh6.s121
  · exact TSPShards.Lower.MQh6.s122
  · exact TSPShards.Lower.MQh6.s123
  · exact TSPShards.Lower.MQh6.s124
  · exact TSPShards.Lower.MQh6.s125
  · exact TSPShards.Lower.MQh6.s126
  · exact TSPShards.Lower.MQh6.s127

set_option maxRecDepth 100000 in
/-- The M shards 128 to 191 of `m06656` pass. -/
theorem m06656_hM_2 : ∀ k < 64, m06656PM (128 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s128
  · exact TSPShards.Lower.MQh6.s129
  · exact TSPShards.Lower.MQh6.s130
  · exact TSPShards.Lower.MQh6.s131
  · exact TSPShards.Lower.MQh6.s132
  · exact TSPShards.Lower.MQh6.s133
  · exact TSPShards.Lower.MQh6.s134
  · exact TSPShards.Lower.MQh6.s135
  · exact TSPShards.Lower.MQh6.s136
  · exact TSPShards.Lower.MQh6.s137
  · exact TSPShards.Lower.MQh6.s138
  · exact TSPShards.Lower.MQh6.s139
  · exact TSPShards.Lower.MQh6.s140
  · exact TSPShards.Lower.MQh6.s141
  · exact TSPShards.Lower.MQh6.s142
  · exact TSPShards.Lower.MQh6.s143
  · exact TSPShards.Lower.MQh6.s144
  · exact TSPShards.Lower.MQh6.s145
  · exact TSPShards.Lower.MQh6.s146
  · exact TSPShards.Lower.MQh6.s147
  · exact TSPShards.Lower.MQh6.s148
  · exact TSPShards.Lower.MQh6.s149
  · exact TSPShards.Lower.MQh6.s150
  · exact TSPShards.Lower.MQh6.s151
  · exact TSPShards.Lower.MQh6.s152
  · exact TSPShards.Lower.MQh6.s153
  · exact TSPShards.Lower.MQh6.s154
  · exact TSPShards.Lower.MQh6.s155
  · exact TSPShards.Lower.MQh6.s156
  · exact TSPShards.Lower.MQh6.s157
  · exact TSPShards.Lower.MQh6.s158
  · exact TSPShards.Lower.MQh6.s159
  · exact TSPShards.Lower.MQh6.s160
  · exact TSPShards.Lower.MQh6.s161
  · exact TSPShards.Lower.MQh6.s162
  · exact TSPShards.Lower.MQh6.s163
  · exact TSPShards.Lower.MQh6.s164
  · exact TSPShards.Lower.MQh6.s165
  · exact TSPShards.Lower.MQh6.s166
  · exact TSPShards.Lower.MQh6.s167
  · exact TSPShards.Lower.MQh6.s168
  · exact TSPShards.Lower.MQh6.s169
  · exact TSPShards.Lower.MQh6.s170
  · exact TSPShards.Lower.MQh6.s171
  · exact TSPShards.Lower.MQh6.s172
  · exact TSPShards.Lower.MQh6.s173
  · exact TSPShards.Lower.MQh6.s174
  · exact TSPShards.Lower.MQh6.s175
  · exact TSPShards.Lower.MQh6.s176
  · exact TSPShards.Lower.MQh6.s177
  · exact TSPShards.Lower.MQh6.s178
  · exact TSPShards.Lower.MQh6.s179
  · exact TSPShards.Lower.MQh6.s180
  · exact TSPShards.Lower.MQh6.s181
  · exact TSPShards.Lower.MQh6.s182
  · exact TSPShards.Lower.MQh6.s183
  · exact TSPShards.Lower.MQh6.s184
  · exact TSPShards.Lower.MQh6.s185
  · exact TSPShards.Lower.MQh6.s186
  · exact TSPShards.Lower.MQh6.s187
  · exact TSPShards.Lower.MQh6.s188
  · exact TSPShards.Lower.MQh6.s189
  · exact TSPShards.Lower.MQh6.s190
  · exact TSPShards.Lower.MQh6.s191

set_option maxRecDepth 100000 in
/-- The M shards 192 to 255 of `m06656` pass. -/
theorem m06656_hM_3 : ∀ k < 64, m06656PM (192 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s192
  · exact TSPShards.Lower.MQh6.s193
  · exact TSPShards.Lower.MQh6.s194
  · exact TSPShards.Lower.MQh6.s195
  · exact TSPShards.Lower.MQh6.s196
  · exact TSPShards.Lower.MQh6.s197
  · exact TSPShards.Lower.MQh6.s198
  · exact TSPShards.Lower.MQh6.s199
  · exact TSPShards.Lower.MQh6.s200
  · exact TSPShards.Lower.MQh6.s201
  · exact TSPShards.Lower.MQh6.s202
  · exact TSPShards.Lower.MQh6.s203
  · exact TSPShards.Lower.MQh6.s204
  · exact TSPShards.Lower.MQh6.s205
  · exact TSPShards.Lower.MQh6.s206
  · exact TSPShards.Lower.MQh6.s207
  · exact TSPShards.Lower.MQh6.s208
  · exact TSPShards.Lower.MQh6.s209
  · exact TSPShards.Lower.MQh6.s210
  · exact TSPShards.Lower.MQh6.s211
  · exact TSPShards.Lower.MQh6.s212
  · exact TSPShards.Lower.MQh6.s213
  · exact TSPShards.Lower.MQh6.s214
  · exact TSPShards.Lower.MQh6.s215
  · exact TSPShards.Lower.MQh6.s216
  · exact TSPShards.Lower.MQh6.s217
  · exact TSPShards.Lower.MQh6.s218
  · exact TSPShards.Lower.MQh6.s219
  · exact TSPShards.Lower.MQh6.s220
  · exact TSPShards.Lower.MQh6.s221
  · exact TSPShards.Lower.MQh6.s222
  · exact TSPShards.Lower.MQh6.s223
  · exact TSPShards.Lower.MQh6.s224
  · exact TSPShards.Lower.MQh6.s225
  · exact TSPShards.Lower.MQh6.s226
  · exact TSPShards.Lower.MQh6.s227
  · exact TSPShards.Lower.MQh6.s228
  · exact TSPShards.Lower.MQh6.s229
  · exact TSPShards.Lower.MQh6.s230
  · exact TSPShards.Lower.MQh6.s231
  · exact TSPShards.Lower.MQh6.s232
  · exact TSPShards.Lower.MQh6.s233
  · exact TSPShards.Lower.MQh6.s234
  · exact TSPShards.Lower.MQh6.s235
  · exact TSPShards.Lower.MQh6.s236
  · exact TSPShards.Lower.MQh6.s237
  · exact TSPShards.Lower.MQh6.s238
  · exact TSPShards.Lower.MQh6.s239
  · exact TSPShards.Lower.MQh6.s240
  · exact TSPShards.Lower.MQh6.s241
  · exact TSPShards.Lower.MQh6.s242
  · exact TSPShards.Lower.MQh6.s243
  · exact TSPShards.Lower.MQh6.s244
  · exact TSPShards.Lower.MQh6.s245
  · exact TSPShards.Lower.MQh6.s246
  · exact TSPShards.Lower.MQh6.s247
  · exact TSPShards.Lower.MQh6.s248
  · exact TSPShards.Lower.MQh6.s249
  · exact TSPShards.Lower.MQh6.s250
  · exact TSPShards.Lower.MQh6.s251
  · exact TSPShards.Lower.MQh6.s252
  · exact TSPShards.Lower.MQh6.s253
  · exact TSPShards.Lower.MQh6.s254
  · exact TSPShards.Lower.MQh6.s255

set_option maxRecDepth 100000 in
/-- The M shards 256 to 319 of `m06656` pass. -/
theorem m06656_hM_4 : ∀ k < 64, m06656PM (256 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s256
  · exact TSPShards.Lower.MQh6.s257
  · exact TSPShards.Lower.MQh6.s258
  · exact TSPShards.Lower.MQh6.s259
  · exact TSPShards.Lower.MQh6.s260
  · exact TSPShards.Lower.MQh6.s261
  · exact TSPShards.Lower.MQh6.s262
  · exact TSPShards.Lower.MQh6.s263
  · exact TSPShards.Lower.MQh6.s264
  · exact TSPShards.Lower.MQh6.s265
  · exact TSPShards.Lower.MQh6.s266
  · exact TSPShards.Lower.MQh6.s267
  · exact TSPShards.Lower.MQh6.s268
  · exact TSPShards.Lower.MQh6.s269
  · exact TSPShards.Lower.MQh6.s270
  · exact TSPShards.Lower.MQh6.s271
  · exact TSPShards.Lower.MQh6.s272
  · exact TSPShards.Lower.MQh6.s273
  · exact TSPShards.Lower.MQh6.s274
  · exact TSPShards.Lower.MQh6.s275
  · exact TSPShards.Lower.MQh6.s276
  · exact TSPShards.Lower.MQh6.s277
  · exact TSPShards.Lower.MQh6.s278
  · exact TSPShards.Lower.MQh6.s279
  · exact TSPShards.Lower.MQh6.s280
  · exact TSPShards.Lower.MQh6.s281
  · exact TSPShards.Lower.MQh6.s282
  · exact TSPShards.Lower.MQh6.s283
  · exact TSPShards.Lower.MQh6.s284
  · exact TSPShards.Lower.MQh6.s285
  · exact TSPShards.Lower.MQh6.s286
  · exact TSPShards.Lower.MQh6.s287
  · exact TSPShards.Lower.MQh6.s288
  · exact TSPShards.Lower.MQh6.s289
  · exact TSPShards.Lower.MQh6.s290
  · exact TSPShards.Lower.MQh6.s291
  · exact TSPShards.Lower.MQh6.s292
  · exact TSPShards.Lower.MQh6.s293
  · exact TSPShards.Lower.MQh6.s294
  · exact TSPShards.Lower.MQh6.s295
  · exact TSPShards.Lower.MQh6.s296
  · exact TSPShards.Lower.MQh6.s297
  · exact TSPShards.Lower.MQh6.s298
  · exact TSPShards.Lower.MQh6.s299
  · exact TSPShards.Lower.MQh6.s300
  · exact TSPShards.Lower.MQh6.s301
  · exact TSPShards.Lower.MQh6.s302
  · exact TSPShards.Lower.MQh6.s303
  · exact TSPShards.Lower.MQh6.s304
  · exact TSPShards.Lower.MQh6.s305
  · exact TSPShards.Lower.MQh6.s306
  · exact TSPShards.Lower.MQh6.s307
  · exact TSPShards.Lower.MQh6.s308
  · exact TSPShards.Lower.MQh6.s309
  · exact TSPShards.Lower.MQh6.s310
  · exact TSPShards.Lower.MQh6.s311
  · exact TSPShards.Lower.MQh6.s312
  · exact TSPShards.Lower.MQh6.s313
  · exact TSPShards.Lower.MQh6.s314
  · exact TSPShards.Lower.MQh6.s315
  · exact TSPShards.Lower.MQh6.s316
  · exact TSPShards.Lower.MQh6.s317
  · exact TSPShards.Lower.MQh6.s318
  · exact TSPShards.Lower.MQh6.s319

set_option maxRecDepth 100000 in
/-- The M shards 320 to 383 of `m06656` pass. -/
theorem m06656_hM_5 : ∀ k < 64, m06656PM (320 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s320
  · exact TSPShards.Lower.MQh6.s321
  · exact TSPShards.Lower.MQh6.s322
  · exact TSPShards.Lower.MQh6.s323
  · exact TSPShards.Lower.MQh6.s324
  · exact TSPShards.Lower.MQh6.s325
  · exact TSPShards.Lower.MQh6.s326
  · exact TSPShards.Lower.MQh6.s327
  · exact TSPShards.Lower.MQh6.s328
  · exact TSPShards.Lower.MQh6.s329
  · exact TSPShards.Lower.MQh6.s330
  · exact TSPShards.Lower.MQh6.s331
  · exact TSPShards.Lower.MQh6.s332
  · exact TSPShards.Lower.MQh6.s333
  · exact TSPShards.Lower.MQh6.s334
  · exact TSPShards.Lower.MQh6.s335
  · exact TSPShards.Lower.MQh6.s336
  · exact TSPShards.Lower.MQh6.s337
  · exact TSPShards.Lower.MQh6.s338
  · exact TSPShards.Lower.MQh6.s339
  · exact TSPShards.Lower.MQh6.s340
  · exact TSPShards.Lower.MQh6.s341
  · exact TSPShards.Lower.MQh6.s342
  · exact TSPShards.Lower.MQh6.s343
  · exact TSPShards.Lower.MQh6.s344
  · exact TSPShards.Lower.MQh6.s345
  · exact TSPShards.Lower.MQh6.s346
  · exact TSPShards.Lower.MQh6.s347
  · exact TSPShards.Lower.MQh6.s348
  · exact TSPShards.Lower.MQh6.s349
  · exact TSPShards.Lower.MQh6.s350
  · exact TSPShards.Lower.MQh6.s351
  · exact TSPShards.Lower.MQh6.s352
  · exact TSPShards.Lower.MQh6.s353
  · exact TSPShards.Lower.MQh6.s354
  · exact TSPShards.Lower.MQh6.s355
  · exact TSPShards.Lower.MQh6.s356
  · exact TSPShards.Lower.MQh6.s357
  · exact TSPShards.Lower.MQh6.s358
  · exact TSPShards.Lower.MQh6.s359
  · exact TSPShards.Lower.MQh6.s360
  · exact TSPShards.Lower.MQh6.s361
  · exact TSPShards.Lower.MQh6.s362
  · exact TSPShards.Lower.MQh6.s363
  · exact TSPShards.Lower.MQh6.s364
  · exact TSPShards.Lower.MQh6.s365
  · exact TSPShards.Lower.MQh6.s366
  · exact TSPShards.Lower.MQh6.s367
  · exact TSPShards.Lower.MQh6.s368
  · exact TSPShards.Lower.MQh6.s369
  · exact TSPShards.Lower.MQh6.s370
  · exact TSPShards.Lower.MQh6.s371
  · exact TSPShards.Lower.MQh6.s372
  · exact TSPShards.Lower.MQh6.s373
  · exact TSPShards.Lower.MQh6.s374
  · exact TSPShards.Lower.MQh6.s375
  · exact TSPShards.Lower.MQh6.s376
  · exact TSPShards.Lower.MQh6.s377
  · exact TSPShards.Lower.MQh6.s378
  · exact TSPShards.Lower.MQh6.s379
  · exact TSPShards.Lower.MQh6.s380
  · exact TSPShards.Lower.MQh6.s381
  · exact TSPShards.Lower.MQh6.s382
  · exact TSPShards.Lower.MQh6.s383

set_option maxRecDepth 100000 in
/-- The M shards 384 to 447 of `m06656` pass. -/
theorem m06656_hM_6 : ∀ k < 64, m06656PM (384 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s384
  · exact TSPShards.Lower.MQh6.s385
  · exact TSPShards.Lower.MQh6.s386
  · exact TSPShards.Lower.MQh6.s387
  · exact TSPShards.Lower.MQh6.s388
  · exact TSPShards.Lower.MQh6.s389
  · exact TSPShards.Lower.MQh6.s390
  · exact TSPShards.Lower.MQh6.s391
  · exact TSPShards.Lower.MQh6.s392
  · exact TSPShards.Lower.MQh6.s393
  · exact TSPShards.Lower.MQh6.s394
  · exact TSPShards.Lower.MQh6.s395
  · exact TSPShards.Lower.MQh6.s396
  · exact TSPShards.Lower.MQh6.s397
  · exact TSPShards.Lower.MQh6.s398
  · exact TSPShards.Lower.MQh6.s399
  · exact TSPShards.Lower.MQh6.s400
  · exact TSPShards.Lower.MQh6.s401
  · exact TSPShards.Lower.MQh6.s402
  · exact TSPShards.Lower.MQh6.s403
  · exact TSPShards.Lower.MQh6.s404
  · exact TSPShards.Lower.MQh6.s405
  · exact TSPShards.Lower.MQh6.s406
  · exact TSPShards.Lower.MQh6.s407
  · exact TSPShards.Lower.MQh6.s408
  · exact TSPShards.Lower.MQh6.s409
  · exact TSPShards.Lower.MQh6.s410
  · exact TSPShards.Lower.MQh6.s411
  · exact TSPShards.Lower.MQh6.s412
  · exact TSPShards.Lower.MQh6.s413
  · exact TSPShards.Lower.MQh6.s414
  · exact TSPShards.Lower.MQh6.s415
  · exact TSPShards.Lower.MQh6.s416
  · exact TSPShards.Lower.MQh6.s417
  · exact TSPShards.Lower.MQh6.s418
  · exact TSPShards.Lower.MQh6.s419
  · exact TSPShards.Lower.MQh6.s420
  · exact TSPShards.Lower.MQh6.s421
  · exact TSPShards.Lower.MQh6.s422
  · exact TSPShards.Lower.MQh6.s423
  · exact TSPShards.Lower.MQh6.s424
  · exact TSPShards.Lower.MQh6.s425
  · exact TSPShards.Lower.MQh6.s426
  · exact TSPShards.Lower.MQh6.s427
  · exact TSPShards.Lower.MQh6.s428
  · exact TSPShards.Lower.MQh6.s429
  · exact TSPShards.Lower.MQh6.s430
  · exact TSPShards.Lower.MQh6.s431
  · exact TSPShards.Lower.MQh6.s432
  · exact TSPShards.Lower.MQh6.s433
  · exact TSPShards.Lower.MQh6.s434
  · exact TSPShards.Lower.MQh6.s435
  · exact TSPShards.Lower.MQh6.s436
  · exact TSPShards.Lower.MQh6.s437
  · exact TSPShards.Lower.MQh6.s438
  · exact TSPShards.Lower.MQh6.s439
  · exact TSPShards.Lower.MQh6.s440
  · exact TSPShards.Lower.MQh6.s441
  · exact TSPShards.Lower.MQh6.s442
  · exact TSPShards.Lower.MQh6.s443
  · exact TSPShards.Lower.MQh6.s444
  · exact TSPShards.Lower.MQh6.s445
  · exact TSPShards.Lower.MQh6.s446
  · exact TSPShards.Lower.MQh6.s447

set_option maxRecDepth 100000 in
/-- The M shards 448 to 511 of `m06656` pass. -/
theorem m06656_hM_7 : ∀ k < 64, m06656PM (448 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s448
  · exact TSPShards.Lower.MQh6.s449
  · exact TSPShards.Lower.MQh6.s450
  · exact TSPShards.Lower.MQh6.s451
  · exact TSPShards.Lower.MQh6.s452
  · exact TSPShards.Lower.MQh6.s453
  · exact TSPShards.Lower.MQh6.s454
  · exact TSPShards.Lower.MQh6.s455
  · exact TSPShards.Lower.MQh6.s456
  · exact TSPShards.Lower.MQh6.s457
  · exact TSPShards.Lower.MQh6.s458
  · exact TSPShards.Lower.MQh6.s459
  · exact TSPShards.Lower.MQh6.s460
  · exact TSPShards.Lower.MQh6.s461
  · exact TSPShards.Lower.MQh6.s462
  · exact TSPShards.Lower.MQh6.s463
  · exact TSPShards.Lower.MQh6.s464
  · exact TSPShards.Lower.MQh6.s465
  · exact TSPShards.Lower.MQh6.s466
  · exact TSPShards.Lower.MQh6.s467
  · exact TSPShards.Lower.MQh6.s468
  · exact TSPShards.Lower.MQh6.s469
  · exact TSPShards.Lower.MQh6.s470
  · exact TSPShards.Lower.MQh6.s471
  · exact TSPShards.Lower.MQh6.s472
  · exact TSPShards.Lower.MQh6.s473
  · exact TSPShards.Lower.MQh6.s474
  · exact TSPShards.Lower.MQh6.s475
  · exact TSPShards.Lower.MQh6.s476
  · exact TSPShards.Lower.MQh6.s477
  · exact TSPShards.Lower.MQh6.s478
  · exact TSPShards.Lower.MQh6.s479
  · exact TSPShards.Lower.MQh6.s480
  · exact TSPShards.Lower.MQh6.s481
  · exact TSPShards.Lower.MQh6.s482
  · exact TSPShards.Lower.MQh6.s483
  · exact TSPShards.Lower.MQh6.s484
  · exact TSPShards.Lower.MQh6.s485
  · exact TSPShards.Lower.MQh6.s486
  · exact TSPShards.Lower.MQh6.s487
  · exact TSPShards.Lower.MQh6.s488
  · exact TSPShards.Lower.MQh6.s489
  · exact TSPShards.Lower.MQh6.s490
  · exact TSPShards.Lower.MQh6.s491
  · exact TSPShards.Lower.MQh6.s492
  · exact TSPShards.Lower.MQh6.s493
  · exact TSPShards.Lower.MQh6.s494
  · exact TSPShards.Lower.MQh6.s495
  · exact TSPShards.Lower.MQh6.s496
  · exact TSPShards.Lower.MQh6.s497
  · exact TSPShards.Lower.MQh6.s498
  · exact TSPShards.Lower.MQh6.s499
  · exact TSPShards.Lower.MQh6.s500
  · exact TSPShards.Lower.MQh6.s501
  · exact TSPShards.Lower.MQh6.s502
  · exact TSPShards.Lower.MQh6.s503
  · exact TSPShards.Lower.MQh6.s504
  · exact TSPShards.Lower.MQh6.s505
  · exact TSPShards.Lower.MQh6.s506
  · exact TSPShards.Lower.MQh6.s507
  · exact TSPShards.Lower.MQh6.s508
  · exact TSPShards.Lower.MQh6.s509
  · exact TSPShards.Lower.MQh6.s510
  · exact TSPShards.Lower.MQh6.s511

set_option maxRecDepth 100000 in
/-- The M shards 512 to 575 of `m06656` pass. -/
theorem m06656_hM_8 : ∀ k < 64, m06656PM (512 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s512
  · exact TSPShards.Lower.MQh6.s513
  · exact TSPShards.Lower.MQh6.s514
  · exact TSPShards.Lower.MQh6.s515
  · exact TSPShards.Lower.MQh6.s516
  · exact TSPShards.Lower.MQh6.s517
  · exact TSPShards.Lower.MQh6.s518
  · exact TSPShards.Lower.MQh6.s519
  · exact TSPShards.Lower.MQh6.s520
  · exact TSPShards.Lower.MQh6.s521
  · exact TSPShards.Lower.MQh6.s522
  · exact TSPShards.Lower.MQh6.s523
  · exact TSPShards.Lower.MQh6.s524
  · exact TSPShards.Lower.MQh6.s525
  · exact TSPShards.Lower.MQh6.s526
  · exact TSPShards.Lower.MQh6.s527
  · exact TSPShards.Lower.MQh6.s528
  · exact TSPShards.Lower.MQh6.s529
  · exact TSPShards.Lower.MQh6.s530
  · exact TSPShards.Lower.MQh6.s531
  · exact TSPShards.Lower.MQh6.s532
  · exact TSPShards.Lower.MQh6.s533
  · exact TSPShards.Lower.MQh6.s534
  · exact TSPShards.Lower.MQh6.s535
  · exact TSPShards.Lower.MQh6.s536
  · exact TSPShards.Lower.MQh6.s537
  · exact TSPShards.Lower.MQh6.s538
  · exact TSPShards.Lower.MQh6.s539
  · exact TSPShards.Lower.MQh6.s540
  · exact TSPShards.Lower.MQh6.s541
  · exact TSPShards.Lower.MQh6.s542
  · exact TSPShards.Lower.MQh6.s543
  · exact TSPShards.Lower.MQh6.s544
  · exact TSPShards.Lower.MQh6.s545
  · exact TSPShards.Lower.MQh6.s546
  · exact TSPShards.Lower.MQh6.s547
  · exact TSPShards.Lower.MQh6.s548
  · exact TSPShards.Lower.MQh6.s549
  · exact TSPShards.Lower.MQh6.s550
  · exact TSPShards.Lower.MQh6.s551
  · exact TSPShards.Lower.MQh6.s552
  · exact TSPShards.Lower.MQh6.s553
  · exact TSPShards.Lower.MQh6.s554
  · exact TSPShards.Lower.MQh6.s555
  · exact TSPShards.Lower.MQh6.s556
  · exact TSPShards.Lower.MQh6.s557
  · exact TSPShards.Lower.MQh6.s558
  · exact TSPShards.Lower.MQh6.s559
  · exact TSPShards.Lower.MQh6.s560
  · exact TSPShards.Lower.MQh6.s561
  · exact TSPShards.Lower.MQh6.s562
  · exact TSPShards.Lower.MQh6.s563
  · exact TSPShards.Lower.MQh6.s564
  · exact TSPShards.Lower.MQh6.s565
  · exact TSPShards.Lower.MQh6.s566
  · exact TSPShards.Lower.MQh6.s567
  · exact TSPShards.Lower.MQh6.s568
  · exact TSPShards.Lower.MQh6.s569
  · exact TSPShards.Lower.MQh6.s570
  · exact TSPShards.Lower.MQh6.s571
  · exact TSPShards.Lower.MQh6.s572
  · exact TSPShards.Lower.MQh6.s573
  · exact TSPShards.Lower.MQh6.s574
  · exact TSPShards.Lower.MQh6.s575

set_option maxRecDepth 100000 in
/-- The M shards 576 to 639 of `m06656` pass. -/
theorem m06656_hM_9 : ∀ k < 64, m06656PM (576 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s576
  · exact TSPShards.Lower.MQh6.s577
  · exact TSPShards.Lower.MQh6.s578
  · exact TSPShards.Lower.MQh6.s579
  · exact TSPShards.Lower.MQh6.s580
  · exact TSPShards.Lower.MQh6.s581
  · exact TSPShards.Lower.MQh6.s582
  · exact TSPShards.Lower.MQh6.s583
  · exact TSPShards.Lower.MQh6.s584
  · exact TSPShards.Lower.MQh6.s585
  · exact TSPShards.Lower.MQh6.s586
  · exact TSPShards.Lower.MQh6.s587
  · exact TSPShards.Lower.MQh6.s588
  · exact TSPShards.Lower.MQh6.s589
  · exact TSPShards.Lower.MQh6.s590
  · exact TSPShards.Lower.MQh6.s591
  · exact TSPShards.Lower.MQh6.s592
  · exact TSPShards.Lower.MQh6.s593
  · exact TSPShards.Lower.MQh6.s594
  · exact TSPShards.Lower.MQh6.s595
  · exact TSPShards.Lower.MQh6.s596
  · exact TSPShards.Lower.MQh6.s597
  · exact TSPShards.Lower.MQh6.s598
  · exact TSPShards.Lower.MQh6.s599
  · exact TSPShards.Lower.MQh6.s600
  · exact TSPShards.Lower.MQh6.s601
  · exact TSPShards.Lower.MQh6.s602
  · exact TSPShards.Lower.MQh6.s603
  · exact TSPShards.Lower.MQh6.s604
  · exact TSPShards.Lower.MQh6.s605
  · exact TSPShards.Lower.MQh6.s606
  · exact TSPShards.Lower.MQh6.s607
  · exact TSPShards.Lower.MQh6.s608
  · exact TSPShards.Lower.MQh6.s609
  · exact TSPShards.Lower.MQh6.s610
  · exact TSPShards.Lower.MQh6.s611
  · exact TSPShards.Lower.MQh6.s612
  · exact TSPShards.Lower.MQh6.s613
  · exact TSPShards.Lower.MQh6.s614
  · exact TSPShards.Lower.MQh6.s615
  · exact TSPShards.Lower.MQh6.s616
  · exact TSPShards.Lower.MQh6.s617
  · exact TSPShards.Lower.MQh6.s618
  · exact TSPShards.Lower.MQh6.s619
  · exact TSPShards.Lower.MQh6.s620
  · exact TSPShards.Lower.MQh6.s621
  · exact TSPShards.Lower.MQh6.s622
  · exact TSPShards.Lower.MQh6.s623
  · exact TSPShards.Lower.MQh6.s624
  · exact TSPShards.Lower.MQh6.s625
  · exact TSPShards.Lower.MQh6.s626
  · exact TSPShards.Lower.MQh6.s627
  · exact TSPShards.Lower.MQh6.s628
  · exact TSPShards.Lower.MQh6.s629
  · exact TSPShards.Lower.MQh6.s630
  · exact TSPShards.Lower.MQh6.s631
  · exact TSPShards.Lower.MQh6.s632
  · exact TSPShards.Lower.MQh6.s633
  · exact TSPShards.Lower.MQh6.s634
  · exact TSPShards.Lower.MQh6.s635
  · exact TSPShards.Lower.MQh6.s636
  · exact TSPShards.Lower.MQh6.s637
  · exact TSPShards.Lower.MQh6.s638
  · exact TSPShards.Lower.MQh6.s639

set_option maxRecDepth 100000 in
/-- The M shards 640 to 703 of `m06656` pass. -/
theorem m06656_hM_10 : ∀ k < 64, m06656PM (640 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s640
  · exact TSPShards.Lower.MQh6.s641
  · exact TSPShards.Lower.MQh6.s642
  · exact TSPShards.Lower.MQh6.s643
  · exact TSPShards.Lower.MQh6.s644
  · exact TSPShards.Lower.MQh6.s645
  · exact TSPShards.Lower.MQh6.s646
  · exact TSPShards.Lower.MQh6.s647
  · exact TSPShards.Lower.MQh6.s648
  · exact TSPShards.Lower.MQh6.s649
  · exact TSPShards.Lower.MQh6.s650
  · exact TSPShards.Lower.MQh6.s651
  · exact TSPShards.Lower.MQh6.s652
  · exact TSPShards.Lower.MQh6.s653
  · exact TSPShards.Lower.MQh6.s654
  · exact TSPShards.Lower.MQh6.s655
  · exact TSPShards.Lower.MQh6.s656
  · exact TSPShards.Lower.MQh6.s657
  · exact TSPShards.Lower.MQh6.s658
  · exact TSPShards.Lower.MQh6.s659
  · exact TSPShards.Lower.MQh6.s660
  · exact TSPShards.Lower.MQh6.s661
  · exact TSPShards.Lower.MQh6.s662
  · exact TSPShards.Lower.MQh6.s663
  · exact TSPShards.Lower.MQh6.s664
  · exact TSPShards.Lower.MQh6.s665
  · exact TSPShards.Lower.MQh6.s666
  · exact TSPShards.Lower.MQh6.s667
  · exact TSPShards.Lower.MQh6.s668
  · exact TSPShards.Lower.MQh6.s669
  · exact TSPShards.Lower.MQh6.s670
  · exact TSPShards.Lower.MQh6.s671
  · exact TSPShards.Lower.MQh6.s672
  · exact TSPShards.Lower.MQh6.s673
  · exact TSPShards.Lower.MQh6.s674
  · exact TSPShards.Lower.MQh6.s675
  · exact TSPShards.Lower.MQh6.s676
  · exact TSPShards.Lower.MQh6.s677
  · exact TSPShards.Lower.MQh6.s678
  · exact TSPShards.Lower.MQh6.s679
  · exact TSPShards.Lower.MQh6.s680
  · exact TSPShards.Lower.MQh6.s681
  · exact TSPShards.Lower.MQh6.s682
  · exact TSPShards.Lower.MQh6.s683
  · exact TSPShards.Lower.MQh6.s684
  · exact TSPShards.Lower.MQh6.s685
  · exact TSPShards.Lower.MQh6.s686
  · exact TSPShards.Lower.MQh6.s687
  · exact TSPShards.Lower.MQh6.s688
  · exact TSPShards.Lower.MQh6.s689
  · exact TSPShards.Lower.MQh6.s690
  · exact TSPShards.Lower.MQh6.s691
  · exact TSPShards.Lower.MQh6.s692
  · exact TSPShards.Lower.MQh6.s693
  · exact TSPShards.Lower.MQh6.s694
  · exact TSPShards.Lower.MQh6.s695
  · exact TSPShards.Lower.MQh6.s696
  · exact TSPShards.Lower.MQh6.s697
  · exact TSPShards.Lower.MQh6.s698
  · exact TSPShards.Lower.MQh6.s699
  · exact TSPShards.Lower.MQh6.s700
  · exact TSPShards.Lower.MQh6.s701
  · exact TSPShards.Lower.MQh6.s702
  · exact TSPShards.Lower.MQh6.s703

set_option maxRecDepth 100000 in
/-- The M shards 704 to 767 of `m06656` pass. -/
theorem m06656_hM_11 : ∀ k < 64, m06656PM (704 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s704
  · exact TSPShards.Lower.MQh6.s705
  · exact TSPShards.Lower.MQh6.s706
  · exact TSPShards.Lower.MQh6.s707
  · exact TSPShards.Lower.MQh6.s708
  · exact TSPShards.Lower.MQh6.s709
  · exact TSPShards.Lower.MQh6.s710
  · exact TSPShards.Lower.MQh6.s711
  · exact TSPShards.Lower.MQh6.s712
  · exact TSPShards.Lower.MQh6.s713
  · exact TSPShards.Lower.MQh6.s714
  · exact TSPShards.Lower.MQh6.s715
  · exact TSPShards.Lower.MQh6.s716
  · exact TSPShards.Lower.MQh6.s717
  · exact TSPShards.Lower.MQh6.s718
  · exact TSPShards.Lower.MQh6.s719
  · exact TSPShards.Lower.MQh6.s720
  · exact TSPShards.Lower.MQh6.s721
  · exact TSPShards.Lower.MQh6.s722
  · exact TSPShards.Lower.MQh6.s723
  · exact TSPShards.Lower.MQh6.s724
  · exact TSPShards.Lower.MQh6.s725
  · exact TSPShards.Lower.MQh6.s726
  · exact TSPShards.Lower.MQh6.s727
  · exact TSPShards.Lower.MQh6.s728
  · exact TSPShards.Lower.MQh6.s729
  · exact TSPShards.Lower.MQh6.s730
  · exact TSPShards.Lower.MQh6.s731
  · exact TSPShards.Lower.MQh6.s732
  · exact TSPShards.Lower.MQh6.s733
  · exact TSPShards.Lower.MQh6.s734
  · exact TSPShards.Lower.MQh6.s735
  · exact TSPShards.Lower.MQh6.s736
  · exact TSPShards.Lower.MQh6.s737
  · exact TSPShards.Lower.MQh6.s738
  · exact TSPShards.Lower.MQh6.s739
  · exact TSPShards.Lower.MQh6.s740
  · exact TSPShards.Lower.MQh6.s741
  · exact TSPShards.Lower.MQh6.s742
  · exact TSPShards.Lower.MQh6.s743
  · exact TSPShards.Lower.MQh6.s744
  · exact TSPShards.Lower.MQh6.s745
  · exact TSPShards.Lower.MQh6.s746
  · exact TSPShards.Lower.MQh6.s747
  · exact TSPShards.Lower.MQh6.s748
  · exact TSPShards.Lower.MQh6.s749
  · exact TSPShards.Lower.MQh6.s750
  · exact TSPShards.Lower.MQh6.s751
  · exact TSPShards.Lower.MQh6.s752
  · exact TSPShards.Lower.MQh6.s753
  · exact TSPShards.Lower.MQh6.s754
  · exact TSPShards.Lower.MQh6.s755
  · exact TSPShards.Lower.MQh6.s756
  · exact TSPShards.Lower.MQh6.s757
  · exact TSPShards.Lower.MQh6.s758
  · exact TSPShards.Lower.MQh6.s759
  · exact TSPShards.Lower.MQh6.s760
  · exact TSPShards.Lower.MQh6.s761
  · exact TSPShards.Lower.MQh6.s762
  · exact TSPShards.Lower.MQh6.s763
  · exact TSPShards.Lower.MQh6.s764
  · exact TSPShards.Lower.MQh6.s765
  · exact TSPShards.Lower.MQh6.s766
  · exact TSPShards.Lower.MQh6.s767

set_option maxRecDepth 100000 in
/-- The M shards 768 to 831 of `m06656` pass. -/
theorem m06656_hM_12 : ∀ k < 64, m06656PM (768 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s768
  · exact TSPShards.Lower.MQh6.s769
  · exact TSPShards.Lower.MQh6.s770
  · exact TSPShards.Lower.MQh6.s771
  · exact TSPShards.Lower.MQh6.s772
  · exact TSPShards.Lower.MQh6.s773
  · exact TSPShards.Lower.MQh6.s774
  · exact TSPShards.Lower.MQh6.s775
  · exact TSPShards.Lower.MQh6.s776
  · exact TSPShards.Lower.MQh6.s777
  · exact TSPShards.Lower.MQh6.s778
  · exact TSPShards.Lower.MQh6.s779
  · exact TSPShards.Lower.MQh6.s780
  · exact TSPShards.Lower.MQh6.s781
  · exact TSPShards.Lower.MQh6.s782
  · exact TSPShards.Lower.MQh6.s783
  · exact TSPShards.Lower.MQh6.s784
  · exact TSPShards.Lower.MQh6.s785
  · exact TSPShards.Lower.MQh6.s786
  · exact TSPShards.Lower.MQh6.s787
  · exact TSPShards.Lower.MQh6.s788
  · exact TSPShards.Lower.MQh6.s789
  · exact TSPShards.Lower.MQh6.s790
  · exact TSPShards.Lower.MQh6.s791
  · exact TSPShards.Lower.MQh6.s792
  · exact TSPShards.Lower.MQh6.s793
  · exact TSPShards.Lower.MQh6.s794
  · exact TSPShards.Lower.MQh6.s795
  · exact TSPShards.Lower.MQh6.s796
  · exact TSPShards.Lower.MQh6.s797
  · exact TSPShards.Lower.MQh6.s798
  · exact TSPShards.Lower.MQh6.s799
  · exact TSPShards.Lower.MQh6.s800
  · exact TSPShards.Lower.MQh6.s801
  · exact TSPShards.Lower.MQh6.s802
  · exact TSPShards.Lower.MQh6.s803
  · exact TSPShards.Lower.MQh6.s804
  · exact TSPShards.Lower.MQh6.s805
  · exact TSPShards.Lower.MQh6.s806
  · exact TSPShards.Lower.MQh6.s807
  · exact TSPShards.Lower.MQh6.s808
  · exact TSPShards.Lower.MQh6.s809
  · exact TSPShards.Lower.MQh6.s810
  · exact TSPShards.Lower.MQh6.s811
  · exact TSPShards.Lower.MQh6.s812
  · exact TSPShards.Lower.MQh6.s813
  · exact TSPShards.Lower.MQh6.s814
  · exact TSPShards.Lower.MQh6.s815
  · exact TSPShards.Lower.MQh6.s816
  · exact TSPShards.Lower.MQh6.s817
  · exact TSPShards.Lower.MQh6.s818
  · exact TSPShards.Lower.MQh6.s819
  · exact TSPShards.Lower.MQh6.s820
  · exact TSPShards.Lower.MQh6.s821
  · exact TSPShards.Lower.MQh6.s822
  · exact TSPShards.Lower.MQh6.s823
  · exact TSPShards.Lower.MQh6.s824
  · exact TSPShards.Lower.MQh6.s825
  · exact TSPShards.Lower.MQh6.s826
  · exact TSPShards.Lower.MQh6.s827
  · exact TSPShards.Lower.MQh6.s828
  · exact TSPShards.Lower.MQh6.s829
  · exact TSPShards.Lower.MQh6.s830
  · exact TSPShards.Lower.MQh6.s831

set_option maxRecDepth 100000 in
/-- The M shards 832 to 838 of `m06656` pass. -/
theorem m06656_hM_13 : ∀ k < 7, m06656PM (832 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.MQh6.s832
  · exact TSPShards.Lower.MQh6.s833
  · exact TSPShards.Lower.MQh6.s834
  · exact TSPShards.Lower.MQh6.s835
  · exact TSPShards.Lower.MQh6.s836
  · exact TSPShards.Lower.MQh6.s837
  · exact TSPShards.Lower.MQh6.s838

/-- The 839 M shards of `m06656` pass (the 14 chunks joined). -/
theorem m06656_hM : ∀ k < 839, m06656PM k := by
  have h1 := m06656_ltAdd (P := m06656PM) (m := 64) (n := 64) m06656_hM_0 m06656_hM_1
  have h2 := m06656_ltAdd (P := m06656PM) (m := 128) (n := 64) h1 m06656_hM_2
  have h3 := m06656_ltAdd (P := m06656PM) (m := 192) (n := 64) h2 m06656_hM_3
  have h4 := m06656_ltAdd (P := m06656PM) (m := 256) (n := 64) h3 m06656_hM_4
  have h5 := m06656_ltAdd (P := m06656PM) (m := 320) (n := 64) h4 m06656_hM_5
  have h6 := m06656_ltAdd (P := m06656PM) (m := 384) (n := 64) h5 m06656_hM_6
  have h7 := m06656_ltAdd (P := m06656PM) (m := 448) (n := 64) h6 m06656_hM_7
  have h8 := m06656_ltAdd (P := m06656PM) (m := 512) (n := 64) h7 m06656_hM_8
  have h9 := m06656_ltAdd (P := m06656PM) (m := 576) (n := 64) h8 m06656_hM_9
  have h10 := m06656_ltAdd (P := m06656PM) (m := 640) (n := 64) h9 m06656_hM_10
  have h11 := m06656_ltAdd (P := m06656PM) (m := 704) (n := 64) h10 m06656_hM_11
  have h12 := m06656_ltAdd (P := m06656PM) (m := 768) (n := 64) h11 m06656_hM_12
  have h13 := m06656_ltAdd (P := m06656PM) (m := 832) (n := 7) h12 m06656_hM_13
  exact h13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The sum of the M bounds of `m06656` is at least `11176631492569958407718 / 10^25` (exact in
natural numbers). -/
theorem m06656_sumM :
    (11176631492569958407718 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 839, WP_N11.fval (m06656BM k) :=
  sum_fval_ge _ _ (fun _ => rfl) 839 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The M bound of `m06656` (Proposition 8.32 (`prop:Mcells`)). -/
theorem m06656_M : ∃ C : MCells kappa0 c0, (11176631492569958407718 : ℝ) / 10 ^ 25 ≤ C.value := by
  obtain ⟨C, hC⟩ :=
    WP_N8c.MCells_of_rangesQuickCut ⟨6, 3, 1/200, 60, 1/200, 50⟩ 8 839 m06656CutM m06656BM
      m06656CutM_mono m06656_hM
  exact ⟨C, le_trans m06656_sumM hC⟩

set_option maxRecDepth 100000 in
/-- Cuts of the W shards of `m06656` (Proposition 8.47 (`prop:cells4`) on W n = 200, q = s = 2). -/
def m06656CutsW : List ℕ :=
    [0, 1400, 2200, 2630, 3400, 3820, 4240, 4660, 5400, 5810, 6220, 6620, 7020, 7420, 7820, 8220,
     8620, 9020, 9420, 9820, 10210, 10600, 10690, 11080, 11470, 11860, 12250, 12640, 13030, 13420,
     13810, 14200, 14300, 14690, 15080, 15470, 15860, 16250, 16640, 17030, 17420, 17810, 18200,
     18320, 18720, 19120, 19520, 19920, 20320, 20720, 21130, 21800, 22210, 22620, 23030, 23440,
     23860, 24280, 24710, 25400, 25830, 26270, 26720, 27420, 27870, 28350, 29070, 29810, 30310,
     31080, 31870, 32690, 33800, 34720, 36230, 38330, 40000]

/-- The cut function of the W shards of `m06656`. -/
def m06656CutW (k : ℕ) : ℕ :=
  List.getD m06656CutsW k 40000

set_option maxRecDepth 100000 in
/-- Bounds of the W shards of `m06656`, as bit patterns of doubles. -/
def m06656BitsW : List UInt64 :=
    [4508233451968916340, 4509991250881730135, 4511338435583312956, 4510541686615971021,
     4513040942912488077, 4513446679401080785, 4513462460458281570, 4513471515725043888,
     4515220311654073664, 4516024819806233698, 4515388172707804782, 4516071594286168062,
     4516783627111045507, 4517316031456818760, 4517697549544850410, 4518090189414893902,
     4518493888879330629, 4518907639871310762, 4519330304108642046, 4518551328753111287,
     4518908220026938085, 4520455800872383270, 4520756230227988445, 4520963257481237575,
     4521080889696755409, 4521164986797569216, 4521287134059386125, 4521503305291361279,
     4521711170391793201, 4521899084481990489, 4522106184194001537, 4523045989789163982,
     4523190741543338083, 4523263523527501763, 4523288632240059182, 4523296366993556148,
     4523320664430174028, 4523391298813136914, 4523509818959245257, 4523665011085454247,
     4523862980617110386, 4524057487184550003, 4525143917597274162, 4525341603031080424,
     4525510915237310046, 4525673104941995691, 4525827773844512003, 4525974377285665402,
     4526112985420946414, 4526210078619457897, 4526254369633503539, 4526791962754383649,
     4526858469212986831, 4526928523715874995, 4526980343379801842, 4527527601903032384,
     4527388675958592665, 4527279051483121787, 4526753112288819491, 4528038524032822132,
     4528611373067665686, 4527887891316551005, 4527566843999810942, 4528971747314847148,
     4527948691673428176, 4529621439101369684, 4528208976293453451, 4530058981349878571,
     4529644270892099553, 4529710600519804387, 4530305600593440919, 4529855021943545380,
     4531072953059043930, 4530781141028694126, 4531442879659816548, 4521725627181348322]

/-- The bounds of the W shards of `m06656` as doubles. -/
def m06656BW (k : ℕ) : Float :=
  Float.ofBits (List.getD m06656BitsW k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The cuts of the W shards of `m06656` are monotone. -/
theorem m06656CutW_mono : Monotone m06656CutW :=
  WP_N10.monotone_getD _ _ (List.isChain_iff_pairwise.mp (by decide +kernel)) (by decide +kernel)

/-- The check of shard `k` of the W shards of `m06656`. -/
def m06656PW (k : ℕ) : Prop :=
  TSPCheck.WFast.rangeFloat ⟨200, 2, 2, 2/25, 203/200, 5/2⟩ (m06656CutW k) (m06656CutW (k + 1))
    (m06656BW k) = true

set_option maxRecDepth 100000 in
/-- The W shards 0 to 63 of `m06656` pass. -/
theorem m06656_hW_0 : ∀ k < 64, m06656PW k := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.Wn200.s00
  · exact TSPShards.Lower.Wn200.s01
  · exact TSPShards.Lower.Wn200.s02
  · exact TSPShards.Lower.Wn200.s03
  · exact TSPShards.Lower.Wn200.s04
  · exact TSPShards.Lower.Wn200.s05
  · exact TSPShards.Lower.Wn200.s06
  · exact TSPShards.Lower.Wn200.s07
  · exact TSPShards.Lower.Wn200.s08
  · exact TSPShards.Lower.Wn200.s09
  · exact TSPShards.Lower.Wn200.s10
  · exact TSPShards.Lower.Wn200.s11
  · exact TSPShards.Lower.Wn200.s12
  · exact TSPShards.Lower.Wn200.s13
  · exact TSPShards.Lower.Wn200.s14
  · exact TSPShards.Lower.Wn200.s15
  · exact TSPShards.Lower.Wn200.s16
  · exact TSPShards.Lower.Wn200.s17
  · exact TSPShards.Lower.Wn200.s18
  · exact TSPShards.Lower.Wn200.s19
  · exact TSPShards.Lower.Wn200.s20
  · exact TSPShards.Lower.Wn200.s21
  · exact TSPShards.Lower.Wn200.s22
  · exact TSPShards.Lower.Wn200.s23
  · exact TSPShards.Lower.Wn200.s24
  · exact TSPShards.Lower.Wn200.s25
  · exact TSPShards.Lower.Wn200.s26
  · exact TSPShards.Lower.Wn200.s27
  · exact TSPShards.Lower.Wn200.s28
  · exact TSPShards.Lower.Wn200.s29
  · exact TSPShards.Lower.Wn200.s30
  · exact TSPShards.Lower.Wn200.s31
  · exact TSPShards.Lower.Wn200.s32
  · exact TSPShards.Lower.Wn200.s33
  · exact TSPShards.Lower.Wn200.s34
  · exact TSPShards.Lower.Wn200.s35
  · exact TSPShards.Lower.Wn200.s36
  · exact TSPShards.Lower.Wn200.s37
  · exact TSPShards.Lower.Wn200.s38
  · exact TSPShards.Lower.Wn200.s39
  · exact TSPShards.Lower.Wn200.s40
  · exact TSPShards.Lower.Wn200.s41
  · exact TSPShards.Lower.Wn200.s42
  · exact TSPShards.Lower.Wn200.s43
  · exact TSPShards.Lower.Wn200.s44
  · exact TSPShards.Lower.Wn200.s45
  · exact TSPShards.Lower.Wn200.s46
  · exact TSPShards.Lower.Wn200.s47
  · exact TSPShards.Lower.Wn200.s48
  · exact TSPShards.Lower.Wn200.s49
  · exact TSPShards.Lower.Wn200.s50
  · exact TSPShards.Lower.Wn200.s51
  · exact TSPShards.Lower.Wn200.s52
  · exact TSPShards.Lower.Wn200.s53
  · exact TSPShards.Lower.Wn200.s54
  · exact TSPShards.Lower.Wn200.s55
  · exact TSPShards.Lower.Wn200.s56
  · exact TSPShards.Lower.Wn200.s57
  · exact TSPShards.Lower.Wn200.s58
  · exact TSPShards.Lower.Wn200.s59
  · exact TSPShards.Lower.Wn200.s60
  · exact TSPShards.Lower.Wn200.s61
  · exact TSPShards.Lower.Wn200.s62
  · exact TSPShards.Lower.Wn200.s63

set_option maxRecDepth 100000 in
/-- The W shards 64 to 75 of `m06656` pass. -/
theorem m06656_hW_1 : ∀ k < 12, m06656PW (64 + k) := by
  intro k hk
  interval_cases k
  · exact TSPShards.Lower.Wn200.s64
  · exact TSPShards.Lower.Wn200.s65
  · exact TSPShards.Lower.Wn200.s66
  · exact TSPShards.Lower.Wn200.s67
  · exact TSPShards.Lower.Wn200.s68
  · exact TSPShards.Lower.Wn200.s69
  · exact TSPShards.Lower.Wn200.s70
  · exact TSPShards.Lower.Wn200.s71
  · exact TSPShards.Lower.Wn200.s72
  · exact TSPShards.Lower.Wn200.s73
  · exact TSPShards.Lower.Wn200.s74
  · exact TSPShards.Lower.Wn200.s75

/-- The 76 W shards of `m06656` pass (the 2 chunks joined). -/
theorem m06656_hW : ∀ k < 76, m06656PW k := by
  have h1 := m06656_ltAdd (P := m06656PW) (m := 64) (n := 12) m06656_hW_0 m06656_hW_1
  exact h1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The sum of the W bounds of `m06656` is at least `2438337312914258517187 / 10^25` (exact in
natural numbers). -/
theorem m06656_sumW :
    (2438337312914258517187 : ℝ) / 10 ^ 25 ≤ ∑ k ∈ Finset.range 76, WP_N11.fval (m06656BW k) :=
  sum_fval_ge _ _ (fun _ => rfl) 76 rfl (by decide +kernel) _ _
    (by decide +kernel)

/-- The W bound of `m06656` (Proposition 8.47 (`prop:cells4`)). -/
theorem m06656_W : (2438337312914258517187 : ℝ) / 10 ^ 25 ≤ W_def kappa0 c0 :=
  le_trans m06656_sumW (
    W_def_ge_of_rangesFast ⟨200, 2, 2, 2/25, 203/200, 5/2⟩ 76 m06656CutW m06656BW m06656CutW_mono
      m06656_hW)

/-- The constant of `m06656` (Theorem 8.49 with the bounds of the shards): `6656 / 10000 ≤ 15/8 κ₀ +
c₀ - (J + 10^-20)/2 + ...`, which gives `B = 0.6656090670`. -/
theorem m06656_value : (6656 : ℝ) / 10 ^ 4 ≤ 15 / 8 * kappa0 + c0 -
    ((5876787474867239987616910 : ℝ) / 10 ^ 25 + 1 / 10 ^ 20) / 2 +
      ((176846506020797389089154 : ℝ) / 10 ^ 25 +
        (59144067355547321229862 : ℝ) / 10 ^ 25 +
        (14543150104607383322329 : ℝ) / 10 ^ 25 +
        (5335714838457605368529 : ℝ) / 10 ^ 25 +
        (11176631492569958407718 : ℝ) / 10 ^ 25 +
        (2438337312914258517187 : ℝ) / 10 ^ 25) := by
  norm_num [kappa0, c0]

/-- Eventual form of `m06656`: `6656 / 10000 - ε ≤ E L_n / √n` for all large `n`, from the shards by
`eventually_lower_B5_of_bounds`. -/
theorem m06656_eventually : ∀ ε > 0, ∀ᶠ n : ℕ in Filter.atTop,
    (6656 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n :=
  WP_N10c.eventually_lower_B5_of_bounds m06656_J m06656_T m06656_T2 m06656_T3 m06656_A m06656_M
    m06656_W (by linarith [m06656_value])

/-- L form of `m06656`: `6656 / 10000 ≤ β` for every BHH constant `β`, from the eventual form. -/
theorem m06656_lower (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (6656 : ℝ) / 10 ^ 4 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ m06656_eventually

end TSPConstant.WP_N10d
-- END gen_shards m06656 data

namespace TSPMain

open Filter

/-- Milestone M1-L, eventual form: `0.652 - ε ≤ E L_n / √n` for all large `n` (J 3,072 × 2,048
and grid T-b, `B = 0.6523566`). -/
theorem expectedTourLength_ge_0652 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (652 : ℝ) / 1000 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  -- BEGIN gen_shards m0652 proof
  exact TSPConstant.WP_N10.m0652_eventually
  -- END gen_shards m0652 proof

/-- Milestone M1-L: `0.652 ≤ β`, from the eventual form. -/
theorem lower_0652 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (652 : ℝ) / 1000 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ expectedTourLength_ge_0652

/-- Milestone M1-L, eventual form: `0.655 - ε ≤ E L_n / √n` for all large `n`. -/
theorem expectedTourLength_ge_0655 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (655 : ℝ) / 1000 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  exact TSPConstant.WP_N10c.eventually_lower_mono (by norm_num)
    TSPConstant.WP_N10c.m0663_eventually

/-- Milestone M1-L: `0.655 ≤ β`, from the eventual form. -/
theorem lower_0655 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (655 : ℝ) / 1000 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ expectedTourLength_ge_0655

/-- Milestone M2-L, eventual form: `0.660 - ε ≤ E L_n / √n` for all large `n`. -/
theorem expectedTourLength_ge_0660 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (660 : ℝ) / 1000 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  exact TSPConstant.WP_N10c.eventually_lower_mono (by norm_num)
    TSPConstant.WP_N10c.m0663_eventually

/-- Milestone M2-L: `0.660 ≤ β`, from the eventual form. -/
theorem lower_0660 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (660 : ℝ) / 1000 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ expectedTourLength_ge_0660

/-- Milestone M3-L, eventual form: `0.6615 - ε ≤ E L_n / √n` for all large `n`. -/
theorem expectedTourLength_ge_06615 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6615 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  exact TSPConstant.WP_N10c.eventually_lower_mono (by norm_num)
    TSPConstant.WP_N10c.m0663_eventually

/-- Milestone M3-L: `0.6615 ≤ β`, from the eventual form. -/
theorem lower_06615 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (6615 : ℝ) / 10 ^ 4 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ expectedTourLength_ge_06615

/-- Milestone M4-L on the Mac, eventual form: `0.663 - ε ≤ E L_n / √n` for all large `n`. -/
theorem expectedTourLength_ge_0663 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (663 : ℝ) / 1000 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  -- BEGIN gen_shards m0663 proof
  exact TSPConstant.WP_N10c.m0663_eventually
  -- END gen_shards m0663 proof

/-- Milestone M4-L on the Mac: `0.663 ≤ β`, from the eventual form. -/
theorem lower_0663 (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (663 : ℝ) / 1000 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ expectedTourLength_ge_0663

/-- The lower bound of the paper (Theorem 1.1) in eventual form: `0.6656 - ε ≤ E L_n / √n` for all
large `n`, so `0.6656 ≤ liminf E L_n / √n`. -/
theorem expectedTourLength_ge_06656 :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      (6656 : ℝ) / 10 ^ 4 - ε ≤ BHHBounds.expectedTourLength n / Real.sqrt n := by
  -- BEGIN gen_shards m06656 proof
  exact TSPConstant.WP_N10d.m06656_eventually
  -- END gen_shards m06656 proof

/-- The lower bound of the paper (Theorem 1.1): `0.6656 ≤ β` with no hypothesis, from the eventual
form. -/
theorem bhh_lower_bound (β : ℝ) (hβ : BHHBounds.IsBHHConstant β) : (6656 : ℝ) / 10 ^ 4 ≤ β :=
  BHHBounds.le_of_eventually_expectedTourLength hβ expectedTourLength_ge_06656

end TSPMain
