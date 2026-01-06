use crate::{field::{fermat::Fp65537, field::Field}, circuits::swifft::reference::{ntt, intt}};
use rand::Rng;

type F = Fp65537;

/// 4.1KiB - Fermat prime p=2^16+1, (log_p=17, m=6, b=7, w=44, n=512). 
pub const LM08_P: u32 = 65537;
pub const LM08_LOG_P: usize = 17;
pub const LM08_N: usize = 512;
pub const LM08_N_FIELD_ELM: F = Fp65537(LM08_N as u32);
pub const LM08_N_INV: u32 = 65409;
pub const LM08_M: usize = 6;
pub const LM08_B: u32 = 7;
pub const LM08_W: u32 = 44;

/// max absolute values for secret key matrix columns
pub const LM08_K1_MAX: u32 = LM08_B;
pub const LM08_K2_MAX: u32 = LM08_B * LM08_W;

/// max absolute value for signature coefficients
pub const LM08_VALID_NORM_SIGNATURE: u32 = 2 * LM08_W * LM08_B;

pub const OMEGA_2N: F = Fp65537(19139);
pub const OMEGA_N: F = Fp65537(15028);

// Macro to convert u32 array to Fp65537 array
macro_rules! fp65537_array {
    ($($x:expr),* $(,)?) => { [$(Fp65537($x)),*] };
}

const OMEGA_2N_POWERS: [F; LM08_N] = fp65537_array![1, 19139, 15028, 44536, 282, 23164, 43528, 41585, 13987, 44085, 19477, 61384, 12114, 45477, 52943, 8520, 8224, 44799, 53027, 43308, 25373, 50214, 11178, 22974, 11653, 4356, 6420, 56042, 9296, 48726, 40941, 9427, 65529, 43499, 10850, 36934, 63281, 11299, 44998, 60542, 19178, 40542, 40795, 33224, 34162, 29406, 35215, 62914, 65282, 34830, 34543, 46758, 59164, 57047, 41650, 12819, 37850, 30689, 14177, 10423, 56706, 3414, 157, 55658, 64, 45230, 44274, 32213, 18048, 40682, 33238, 39960, 43187, 3349, 1325, 61893, 54389, 26900, 45965, 20984, 2040, 49045, 51341, 19158, 50984, 2383, 60022, 28522, 24885, 16636, 17658, 47690, 5111, 38225, 64281, 13495, 65025, 31382, 39030, 4444, 52227, 2229, 61781, 8005, 47726, 38745, 54937, 29152, 23647, 46948, 25502, 28739, 49217, 862, 48031, 43347, 50887, 46473, 44120, 33972, 63068, 63523, 55347, 11702, 24649, 21885, 10048, 23114, 4096, 11092, 15445, 29985, 40943, 47705, 30048, 1497, 11414, 17725, 19263, 28932, 7435, 17638, 58132, 32236, 65023, 58641, 8974, 46446, 51663, 21438, 40262, 55909, 19752, 16112, 15983, 37458, 64956, 21531, 50690, 11699, 32769, 42338, 7514, 22268, 141, 11582, 21764, 53561, 39762, 54811, 42507, 30692, 6057, 55507, 59240, 4260, 4112, 55168, 59282, 21654, 45455, 25107, 5589, 11487, 38595, 2178, 3210, 28021, 4648, 24363, 53239, 37482, 65533, 54518, 5425, 18467, 64409, 38418, 22499, 30271, 9589, 20271, 53166, 16612, 17081, 14703, 50376, 31457, 32641, 17415, 50040, 23379, 29582, 61292, 20825, 39178, 18925, 48113, 39857, 37980, 28353, 1707, 32847, 27829, 32, 22615, 22137, 48875, 9024, 20341, 16619, 19980, 54362, 34443, 33431, 63715, 59963, 13450, 55751, 10492, 1020, 57291, 58439, 9579, 25492, 33960, 30011, 14261, 45211, 8318, 8829, 23845, 35324, 51881, 64909, 39516, 65281, 15691, 19515, 2222, 58882, 33883, 63659, 36771, 23863, 52141, 60237, 14576, 44592, 23474, 12751, 47138, 57377, 431, 56784, 54442, 58212, 56005, 22060, 16986, 31534, 64530, 60442, 5851, 45093, 43711, 5024, 11557, 2048, 5546, 40491, 47761, 53240, 56621, 15024, 33517, 5707, 41631, 42400, 14466, 36486, 8819, 29066, 16118, 65280, 62089, 4487, 23223, 58600, 10719, 20131, 60723, 9876, 8056, 40760, 18729, 32478, 43534, 25345, 38618, 49153, 21169, 3757, 11134, 32839, 5791, 10882, 59549, 19881, 60174, 54022, 15346, 35797, 60522, 29620, 2130, 2056, 27584, 29641, 10827, 55496, 45322, 35563, 38512, 52066, 1089, 1605, 46779, 2324, 44950, 59388, 18741, 65535, 27259, 35481, 42002, 64973, 19209, 44018, 47904, 37563, 42904, 26583, 8306, 41309, 40120, 25188, 48497, 49089, 41476, 25020, 44458, 14791, 30646, 43181, 19589, 42231, 56825, 52697, 18990, 46945, 33622, 49192, 46683, 16, 44076, 43837, 57206, 4512, 42939, 41078, 9990, 27181, 49990, 49484, 64626, 62750, 6725, 60644, 5246, 510, 61414, 61988, 37558, 12746, 16980, 47774, 39899, 55374, 4159, 37183, 44691, 17662, 58709, 65223, 19758, 65409, 40614, 42526, 1111, 29441, 49710, 64598, 51154, 44700, 58839, 62887, 7288, 22296, 11737, 39144, 23569, 61457, 32984, 28392, 27221, 29106, 60771, 11030, 8493, 15767, 32265, 30221, 35694, 55315, 54624, 2512, 38547, 1024, 2773, 53014, 56649, 26620, 61079, 7512, 49527, 35622, 53584, 21200, 7233, 18243, 37178, 14533, 8059, 32640, 63813, 35012, 44380, 29300, 38128, 42834, 63130, 4938, 4028, 20380, 42133, 16239, 21767, 45441, 19309, 57345, 43353, 34647, 5567, 49188, 35664, 5441, 62543, 42709, 30087, 27011, 7673, 50667, 30261, 14810, 1065, 1028, 13792, 47589, 38182, 27748, 22661, 50550, 19256, 26033, 33313, 33571, 56158, 1162, 22475, 29694, 42139];
const OMEGA_2N_INV_POWERS: [F; LM08_N] = fp65537_array![1, 23398, 35843, 43062, 64375, 9379, 31966, 32224, 39504, 46281, 14987, 42876, 37789, 27355, 17948, 51745, 64509, 64472, 50727, 35276, 14870, 57864, 38526, 35450, 22828, 2994, 60096, 29873, 16349, 59970, 30890, 22184, 8192, 46228, 20096, 43770, 49298, 23404, 45157, 61509, 60599, 2407, 22703, 27409, 36237, 21157, 30525, 1724, 32897, 57478, 51004, 28359, 47294, 58304, 44337, 11953, 29915, 16010, 58025, 4458, 38917, 8888, 12523, 62764, 64513, 26990, 63025, 10913, 10222, 29843, 35316, 33272, 49770, 57044, 54507, 4766, 36431, 38316, 37145, 32553, 4080, 41968, 26393, 53800, 43241, 58249, 2650, 6698, 20837, 14383, 939, 15827, 36096, 64426, 23011, 24923, 128, 45779, 314, 6828, 47875, 20846, 28354, 61378, 10163, 25638, 17763, 48557, 52791, 27979, 3549, 4123, 65027, 60291, 4893, 58812, 2787, 911, 16053, 15547, 38356, 55547, 24459, 22598, 61025, 8331, 21700, 21461, 65521, 18854, 16345, 31915, 18592, 46547, 12840, 8712, 23306, 45948, 22356, 34891, 50746, 21079, 40517, 24061, 16448, 17040, 40349, 25417, 24228, 57231, 38954, 22633, 27974, 17633, 21519, 46328, 564, 23535, 30056, 38278, 2, 46796, 6149, 20587, 63213, 18758, 63932, 64448, 13471, 27025, 29974, 20215, 10041, 54710, 35896, 37953, 63481, 63407, 35917, 5015, 29740, 50191, 11515, 5363, 45656, 5988, 54655, 59746, 32698, 54403, 61780, 44368, 16384, 26919, 40192, 22003, 33059, 46808, 24777, 57481, 55661, 4814, 45406, 54818, 6937, 42314, 61050, 3448, 257, 49419, 36471, 56718, 29051, 51071, 23137, 23906, 59830, 32020, 50513, 8916, 12297, 17776, 25046, 59991, 63489, 53980, 60513, 21826, 20444, 59686, 5095, 1007, 34003, 48551, 43477, 9532, 7325, 11095, 8753, 65106, 8160, 18399, 52786, 42063, 20945, 50961, 5300, 13396, 41674, 28766, 1878, 31654, 6655, 63315, 46022, 49846, 256, 26021, 628, 13656, 30213, 41692, 56708, 57219, 20326, 51276, 35526, 31577, 40045, 55958, 7098, 8246, 64517, 55045, 9786, 52087, 5574, 1822, 32106, 31094, 11175, 45557, 48918, 45196, 56513, 16662, 43400, 42922, 65505, 37708, 32690, 63830, 37184, 27557, 25680, 17424, 46612, 26359, 44712, 4245, 35955, 42158, 15497, 48122, 32896, 34080, 15161, 50834, 48456, 48925, 12371, 45266, 55948, 35266, 43038, 27119, 1128, 47070, 60112, 11019, 4, 28055, 12298, 41174, 60889, 37516, 62327, 63359, 26942, 54050, 59948, 40430, 20082, 43883, 6255, 10369, 61425, 61277, 6297, 10030, 59480, 34845, 23030, 10726, 25775, 11976, 43773, 53955, 65396, 43269, 58023, 23199, 32768, 53838, 14847, 44006, 581, 28079, 49554, 49425, 45785, 9628, 25275, 44099, 13874, 19091, 56563, 6896, 514, 33301, 7405, 47899, 58102, 36605, 46274, 47812, 54123, 64040, 35489, 17832, 24594, 35552, 50092, 54445, 61441, 42423, 55489, 43652, 40888, 53835, 10190, 2014, 2469, 31565, 21417, 19064, 14650, 22190, 17506, 64675, 16320, 36798, 40035, 18589, 41890, 36385, 10600, 26792, 17811, 57532, 3756, 63308, 13310, 61093, 26507, 34155, 512, 52042, 1256, 27312, 60426, 17847, 47879, 48901, 40652, 37015, 5515, 63154, 14553, 46379, 14196, 16492, 63497, 44553, 19572, 38637, 11148, 3644, 64212, 62188, 22350, 25577, 32299, 24855, 47489, 33324, 21263, 20307, 65473, 9879, 65380, 62123, 8831, 55114, 51360, 34848, 27687, 52718, 23887, 8490, 6373, 18779, 30994, 30707, 255, 2623, 30322, 36131, 31375, 32313, 24742, 24995, 46359, 4995, 20539, 54238, 2256, 28603, 54687, 22038, 8, 56110, 24596, 16811, 56241, 9495, 59117, 61181, 53884, 42563, 54359, 15323, 40164, 22229, 12510, 20738, 57313, 57017, 12594, 20060, 53423, 4153, 46060, 21452, 51550, 23952, 22009, 42373, 65255, 21001, 50509, 46398];
const OMEGA_N_POWERS: [F; LM08_N] = fp65537_array![1, 15028, 282, 43528, 13987, 19477, 12114, 52943, 8224, 53027, 25373, 11178, 11653, 6420, 9296, 40941, 65529, 10850, 63281, 44998, 19178, 40795, 34162, 35215, 65282, 34543, 59164, 41650, 37850, 14177, 56706, 157, 64, 44274, 18048, 33238, 43187, 1325, 54389, 45965, 2040, 51341, 50984, 60022, 24885, 17658, 5111, 64281, 65025, 39030, 52227, 61781, 47726, 54937, 23647, 25502, 49217, 48031, 50887, 44120, 63068, 55347, 24649, 10048, 4096, 15445, 40943, 30048, 11414, 19263, 7435, 58132, 65023, 8974, 51663, 40262, 19752, 15983, 64956, 50690, 32769, 7514, 141, 21764, 39762, 42507, 6057, 59240, 4112, 59282, 45455, 5589, 38595, 3210, 4648, 53239, 65533, 5425, 64409, 22499, 9589, 53166, 17081, 50376, 32641, 50040, 29582, 20825, 18925, 39857, 28353, 32847, 32, 22137, 9024, 16619, 54362, 33431, 59963, 55751, 1020, 58439, 25492, 30011, 45211, 8829, 35324, 64909, 65281, 19515, 58882, 63659, 23863, 60237, 44592, 12751, 57377, 56784, 58212, 22060, 31534, 60442, 45093, 5024, 2048, 40491, 53240, 15024, 5707, 42400, 36486, 29066, 65280, 4487, 58600, 20131, 9876, 40760, 32478, 25345, 49153, 3757, 32839, 10882, 19881, 54022, 35797, 29620, 2056, 29641, 55496, 35563, 52066, 1605, 2324, 59388, 65535, 35481, 64973, 44018, 37563, 26583, 41309, 25188, 49089, 25020, 14791, 43181, 42231, 52697, 46945, 49192, 16, 43837, 4512, 41078, 27181, 49484, 62750, 60644, 510, 61988, 12746, 47774, 55374, 37183, 17662, 65223, 65409, 42526, 29441, 64598, 44700, 62887, 22296, 39144, 61457, 28392, 29106, 11030, 15767, 30221, 55315, 2512, 1024, 53014, 26620, 7512, 35622, 21200, 18243, 14533, 32640, 35012, 29300, 42834, 4938, 20380, 16239, 45441, 57345, 34647, 49188, 5441, 42709, 27011, 50667, 14810, 1028, 47589, 27748, 50550, 26033, 33571, 1162, 29694, 65536, 50509, 65255, 22009, 51550, 46060, 53423, 12594, 57313, 12510, 40164, 54359, 53884, 59117, 56241, 24596, 8, 54687, 2256, 20539, 46359, 24742, 31375, 30322, 255, 30994, 6373, 23887, 27687, 51360, 8831, 65380, 65473, 21263, 47489, 32299, 22350, 64212, 11148, 19572, 63497, 14196, 14553, 5515, 40652, 47879, 60426, 1256, 512, 26507, 13310, 3756, 17811, 10600, 41890, 40035, 16320, 17506, 14650, 21417, 2469, 10190, 40888, 55489, 61441, 50092, 24594, 35489, 54123, 46274, 58102, 7405, 514, 56563, 13874, 25275, 45785, 49554, 581, 14847, 32768, 58023, 65396, 43773, 25775, 23030, 59480, 6297, 61425, 6255, 20082, 59948, 26942, 62327, 60889, 12298, 4, 60112, 1128, 43038, 55948, 12371, 48456, 15161, 32896, 15497, 35955, 44712, 46612, 25680, 37184, 32690, 65505, 43400, 56513, 48918, 11175, 32106, 5574, 9786, 64517, 7098, 40045, 35526, 20326, 56708, 30213, 628, 256, 46022, 6655, 1878, 41674, 5300, 20945, 52786, 8160, 8753, 7325, 43477, 34003, 5095, 20444, 60513, 63489, 25046, 12297, 50513, 59830, 23137, 29051, 36471, 257, 61050, 6937, 45406, 55661, 24777, 33059, 40192, 16384, 61780, 32698, 54655, 45656, 11515, 29740, 35917, 63481, 35896, 10041, 29974, 13471, 63932, 63213, 6149, 2, 30056, 564, 21519, 27974, 38954, 24228, 40349, 16448, 40517, 50746, 22356, 23306, 12840, 18592, 16345, 65521, 21700, 61025, 24459, 38356, 16053, 2787, 4893, 65027, 3549, 52791, 17763, 10163, 28354, 47875, 314, 128, 23011, 36096, 939, 20837, 2650, 43241, 26393, 4080, 37145, 36431, 54507, 49770, 35316, 10222, 63025, 64513, 12523, 38917, 58025, 29915, 44337, 47294, 51004, 32897, 30525, 36237, 22703, 60599, 45157, 49298, 20096, 8192, 30890, 16349, 60096, 22828, 38526, 14870, 50727, 64509, 17948, 37789, 14987, 39504, 31966, 64375, 35843];
const OMEGA_N_INVERSE_POWERS: [F; LM08_N] = fp65537_array![1, 35843, 64375, 31966, 39504, 14987, 37789, 17948, 64509, 50727, 14870, 38526, 22828, 60096, 16349, 30890, 8192, 20096, 49298, 45157, 60599, 22703, 36237, 30525, 32897, 51004, 47294, 44337, 29915, 58025, 38917, 12523, 64513, 63025, 10222, 35316, 49770, 54507, 36431, 37145, 4080, 26393, 43241, 2650, 20837, 939, 36096, 23011, 128, 314, 47875, 28354, 10163, 17763, 52791, 3549, 65027, 4893, 2787, 16053, 38356, 24459, 61025, 21700, 65521, 16345, 18592, 12840, 23306, 22356, 50746, 40517, 16448, 40349, 24228, 38954, 27974, 21519, 564, 30056, 2, 6149, 63213, 63932, 13471, 29974, 10041, 35896, 63481, 35917, 29740, 11515, 45656, 54655, 32698, 61780, 16384, 40192, 33059, 24777, 55661, 45406, 6937, 61050, 257, 36471, 29051, 23137, 59830, 50513, 12297, 25046, 63489, 60513, 20444, 5095, 34003, 43477, 7325, 8753, 8160, 52786, 20945, 5300, 41674, 1878, 6655, 46022, 256, 628, 30213, 56708, 20326, 35526, 40045, 7098, 64517, 9786, 5574, 32106, 11175, 48918, 56513, 43400, 65505, 32690, 37184, 25680, 46612, 44712, 35955, 15497, 32896, 15161, 48456, 12371, 55948, 43038, 1128, 60112, 4, 12298, 60889, 62327, 26942, 59948, 20082, 6255, 61425, 6297, 59480, 23030, 25775, 43773, 65396, 58023, 32768, 14847, 581, 49554, 45785, 25275, 13874, 56563, 514, 7405, 58102, 46274, 54123, 35489, 24594, 50092, 61441, 55489, 40888, 10190, 2469, 21417, 14650, 17506, 16320, 40035, 41890, 10600, 17811, 3756, 13310, 26507, 512, 1256, 60426, 47879, 40652, 5515, 14553, 14196, 63497, 19572, 11148, 64212, 22350, 32299, 47489, 21263, 65473, 65380, 8831, 51360, 27687, 23887, 6373, 30994, 255, 30322, 31375, 24742, 46359, 20539, 2256, 54687, 8, 24596, 56241, 59117, 53884, 54359, 40164, 12510, 57313, 12594, 53423, 46060, 51550, 22009, 65255, 50509, 65536, 29694, 1162, 33571, 26033, 50550, 27748, 47589, 1028, 14810, 50667, 27011, 42709, 5441, 49188, 34647, 57345, 45441, 16239, 20380, 4938, 42834, 29300, 35012, 32640, 14533, 18243, 21200, 35622, 7512, 26620, 53014, 1024, 2512, 55315, 30221, 15767, 11030, 29106, 28392, 61457, 39144, 22296, 62887, 44700, 64598, 29441, 42526, 65409, 65223, 17662, 37183, 55374, 47774, 12746, 61988, 510, 60644, 62750, 49484, 27181, 41078, 4512, 43837, 16, 49192, 46945, 52697, 42231, 43181, 14791, 25020, 49089, 25188, 41309, 26583, 37563, 44018, 64973, 35481, 65535, 59388, 2324, 1605, 52066, 35563, 55496, 29641, 2056, 29620, 35797, 54022, 19881, 10882, 32839, 3757, 49153, 25345, 32478, 40760, 9876, 20131, 58600, 4487, 65280, 29066, 36486, 42400, 5707, 15024, 53240, 40491, 2048, 5024, 45093, 60442, 31534, 22060, 58212, 56784, 57377, 12751, 44592, 60237, 23863, 63659, 58882, 19515, 65281, 64909, 35324, 8829, 45211, 30011, 25492, 58439, 1020, 55751, 59963, 33431, 54362, 16619, 9024, 22137, 32, 32847, 28353, 39857, 18925, 20825, 29582, 50040, 32641, 50376, 17081, 53166, 9589, 22499, 64409, 5425, 65533, 53239, 4648, 3210, 38595, 5589, 45455, 59282, 4112, 59240, 6057, 42507, 39762, 21764, 141, 7514, 32769, 50690, 64956, 15983, 19752, 40262, 51663, 8974, 65023, 58132, 7435, 19263, 11414, 30048, 40943, 15445, 4096, 10048, 24649, 55347, 63068, 44120, 50887, 48031, 49217, 25502, 23647, 54937, 47726, 61781, 52227, 39030, 65025, 64281, 5111, 17658, 24885, 60022, 50984, 51341, 2040, 45965, 54389, 1325, 43187, 33238, 18048, 44274, 64, 157, 56706, 14177, 37850, 41650, 59164, 34543, 65282, 35215, 34162, 40795, 19178, 44998, 63281, 10850, 65529, 40941, 9296, 6420, 11653, 11178, 25373, 53027, 8224, 52943, 12114, 19477, 13987, 43528, 282, 15028];

#[derive(Clone, Eq, PartialEq, Debug)]
pub struct RingElement<F: Field> { coeffs: Vec<F> }

impl RingElement<F> {
    fn new(coeffs: Vec<F>) -> Self {
        Self { coeffs }
    }
    fn random(rng: &mut impl Rng) -> Self {
        Self { coeffs: (0..LM08_N).map(|_| F::random(rng)).collect::<Vec<F>>() }
    }
    fn zero() -> Self {
        Self { coeffs: vec![F::ZERO; LM08_N]}
    }
    fn one() -> Self {
        let mut coeffs = vec![F::ZERO; LM08_N];
        coeffs[LM08_N - 1] = F::ONE;
        Self { coeffs }
    }
}


/// LM08 one-time digital signature scheme for the following Ring-SIS Construction in section 4.2
/// 
/// H \in R^{1xm}
/// [k1, k2] \in R^{mx2}
/// m [m1, 1] \in R^2
/// 
/// https://eprint.iacr.org/2013/746.pdf
pub struct LM08 {
    // hash matrix in frequency domain, shape (1, m)
    h_freq: Vec<RingElement<F>>,     

    // secret key in frequency domain, shape (m, 2)
    // k1, k2 are the column vectors
    k1_freq: Option<Vec<RingElement<F>>>,  
    k2_freq: Option<Vec<RingElement<F>>>,   

    // public key in frequency domain: K_hat = H @ K, shape (1, 2) 
    k_hat_freq: Option<Vec<RingElement<F>>>,
}

impl LM08 {
    pub fn new(rng: &mut impl Rng) -> Self {
        // sample R^{1 x m} hash matrix (each R element has n coefficients)
        // begins in the time domain
        let mut h_freq = Vec::with_capacity(LM08_M);
        for _ in 0..(LM08_M) { h_freq.push(RingElement::random(rng)); }

        // transform hash matrix to frequency domain and convert to Vec<Vec<F>> format
        h_freq.iter_mut().for_each(|ring_elm| negacyclic_ntt(&mut ring_elm.coeffs));

        Self { h_freq, k1_freq: None, k2_freq: None, k_hat_freq: None }
    }

    pub fn key_gen(&mut self, rng: &mut impl Rng) {
        let (mut k1, mut k2) = (Vec::with_capacity(LM08_M), Vec::with_capacity(LM08_M));

        for _ in 0..LM08_M {
            let (mut k1_coeffs, mut k2_coeffs) = (Vec::with_capacity(LM08_N), Vec::with_capacity(LM08_N));

            // generate ring elm coeffs according to inf norm bounds
            // sample uniformly in [-K_MAX, +K_MAX] (centered representation)
            for _ in 0..LM08_N {
                // Sample t in [0, 2*K_MAX), then map to [-K_MAX, K_MAX] in Z_p
                let coeff_k1: u32 = rng.random_range(0..(2 * LM08_K1_MAX));
                let coeff_k2: u32 = rng.random_range(0..(2 * LM08_K2_MAX));
                
                // Map: (p - K_MAX + t) % p gives values in [p-K_MAX, p-K_MAX+2*K_MAX) mod p
                // which represents [-K_MAX, K_MAX] in centered representation
                k1_coeffs.push(Fp65537((LM08_P - LM08_K1_MAX + coeff_k1) % LM08_P));
                k2_coeffs.push(Fp65537((LM08_P - LM08_K2_MAX + coeff_k2) % LM08_P));
            }

            // check norm bound
            debug_assert!(infinity_norm(&k1_coeffs).0 <= LM08_K1_MAX);
            debug_assert!(infinity_norm(&k2_coeffs).0 <= LM08_K2_MAX);

            k1.push(RingElement::new(k1_coeffs));
            k2.push(RingElement::new(k2_coeffs));
        }

        // transform secret key to frequency domain
        (self.k1_freq, self.k2_freq) = (Some(k1), Some(k2));
        for i in 0..LM08_M {
            negacyclic_ntt(&mut self.k1_freq.as_mut().unwrap()[i].coeffs);
            negacyclic_ntt(&mut self.k2_freq.as_mut().unwrap()[i].coeffs);
        }

        // Compute public key: K_hat = H @ K with shape (1, 2)
        self.compute_public_key();
    }

    fn compute_public_key(&mut self) {
        let k1 = self.k1_freq.as_ref().unwrap();
        let k2 = self.k2_freq.as_ref().unwrap();
        
        // shape (m, 2) in row major
        let k_matrix_freq: Vec<RingElement<F>> = 
            (0..LM08_M).flat_map(|i| [k1[i].clone(), k2[i].clone()]).collect();

        // Compute K_hat = H @ K, shape (1, m) @ (m, 2) --> (1, 2)
        let mut k_hat_freq = vec![RingElement::zero(), RingElement::zero()];
        matmul_poly_matrix_in_ntt_domain(
            &self.h_freq, &k_matrix_freq, &mut k_hat_freq, 1,  LM08_M, 2);

        self.k_hat_freq = Some(k_hat_freq);
    }

    // Signs a message m by s = Km w/ private key [k1, k2], returns signature s of shape (m, 1)
    /// signature is returned in the time domain
    pub fn sign(&self, msg: &Vec<RingElement<F>>) -> Vec<RingElement<F>> {
        debug_assert_eq!(msg.len(), 2);

        // bring msg to frequency domain, shape (2, 1)
        let mut msg_freq = msg.clone();
        negacyclic_ntt(&mut msg_freq[0].coeffs);
        negacyclic_ntt(&mut msg_freq[1].coeffs);

        // gather row major k matrix from individual column vectors, shape (m, 2)
        let (k1, k2) = (self.k1_freq.as_ref().unwrap(), self.k2_freq.as_ref().unwrap());
        let k_matrix_freq: Vec<RingElement<F>> = 
            (0..LM08_M).flat_map(|i| [k1[i].clone(), k2[i].clone()]).collect();

        // s = Km: (m, 2) @ (2, 1) --> (m, 1)
        let mut s = vec![RingElement::zero(); LM08_M];
        matmul_poly_matrix_in_ntt_domain(&k_matrix_freq, &msg_freq, &mut s, LM08_M, 2, 1);
        for elm in s.iter_mut() { negacyclic_intt(&mut elm.coeffs); }

        s
    }

    /// Checks H @ s = K_hat @ m
    pub fn verify(&self, msg: &Vec<RingElement<F>>, s_time: &Vec<RingElement<F>>, k_hat_freq: &Vec<RingElement<F>>) {

        // bring msg to frequency domain, shape (2, 1)
        let mut msg_freq = msg.clone();
        negacyclic_ntt(&mut msg_freq[0].coeffs);
        negacyclic_ntt(&mut msg_freq[1].coeffs);

        // bring signature to frequency domain
        let mut s_freq = s_time.clone();
        for elm in s_freq.iter_mut() { negacyclic_ntt(&mut elm.coeffs); }

        // outputs, both in frequency domain to begin with
        let (mut h_s, mut k_hat_m) = (vec![RingElement::zero()], vec![RingElement::zero()]);

        // H @ s: (1, m) @ (m, 1) --> (1, 1)
        matmul_poly_matrix_in_ntt_domain(&self.h_freq, &s_freq, &mut h_s, 1, LM08_M, 1);
        debug_assert_eq!(h_s.len(), 1);

        // K_hat @ m: (1, 2) @ (2, 1) --> (1, 1)
        matmul_poly_matrix_in_ntt_domain(k_hat_freq, &msg_freq, &mut k_hat_m, 1, 2, 1);
        debug_assert_eq!(k_hat_m.len(), 1);

        // convert back to time domain for norm bound check
        negacyclic_intt(&mut h_s[0].coeffs);
        negacyclic_intt(&mut k_hat_m[0].coeffs);

        // check that h_s = k_hat_m, shape (1, 1)
        assert_eq!(h_s[0], k_hat_m[0]);

        // check signature norm bound
        for elm in s_time.iter() {
            assert!(infinity_norm(&elm.coeffs).0 <= LM08_VALID_NORM_SIGNATURE);
        }
    }
}

/// largest absolute value of any element in a vector (centered representation)
pub fn infinity_norm(vector: &[F]) -> F {
    let mut max_magnitude = 0u32;
    for &x in vector.iter() {
        // Compute centered absolute value: min(x.0, p - x.0)
        let abs_centered = if x.0 <= LM08_P / 2 { x.0 } else { LM08_P - x.0 };
        if abs_centered > max_magnitude {
            max_magnitude = abs_centered;
        }
    }
    Fp65537(max_magnitude)
}

/// Sum of absolute value of each elm in a vector (centered representation)
pub fn one_norm(vector: &[F]) -> F {
    let mut sum: u32 = 0;
    for &x in vector.iter() {
        // sum centered absolute values: min(x.0, p - x.0)
        sum += if x.0 <= LM08_P / 2 { x.0 } else { LM08_P - x.0 };
    }
    Fp65537(sum)
}

/// Sets up a ring element coefficient vector for a negacyclic convolution by 
/// applying twist preprocessing and ntt, returns vector in frequncy domain
/// 
/// Note on NTT: for a cyclic convolution, we need a primitive n-th root of unity,
/// for cooley-tukey. However, for a negacyclic convolution, prior to the ntt, we 
/// apply the twist preprocessing, which requires powers of a primitive 2n-th root of unity.
pub fn negacyclic_ntt(polynomial: &mut [F]) {
    debug_assert_eq!(polynomial.len(), LM08_N);
    for i in 0..polynomial.len() { polynomial[i] *= OMEGA_2N_POWERS[i]; }
    ntt(polynomial, OMEGA_N);
}

/// Inversion of necacylic convolution setup for a ring element coefficient vector
/// by applying intt then twist preprocessing, returns vector in time domain
/// 
/// Note on NTT: for a cyclic convolution, we need a primitive n-th root of unity,
/// for cooley-tukey. However, for a negacyclic convolution, prior to the ntt, we 
/// apply the twist preprocessing, which requires powers of a primitive 2n-th root of unity.
/// This is undone here in reverse order w/ intt and inverse powers of 2n-th root of unity.
pub fn negacyclic_intt(polynomial: &mut [F]) {
    debug_assert_eq!(polynomial.len(), LM08_N);
    intt(polynomial, OMEGA_N, LM08_N_FIELD_ELM);
    for i in 0..polynomial.len() { polynomial[i] *= OMEGA_2N_INV_POWERS[i]; }
}

/// A @ B = C, where A, B have ring elements in the frequency domain
    pub fn matmul_poly_matrix_in_ntt_domain(a: &[RingElement<F>], b: &[RingElement<F>], c: &mut [RingElement<F>], rows_a: usize, cols_a: usize, cols_b: usize) {
    // zero out c matrix
    for i in 0..(rows_a * cols_b) {
        debug_assert_eq!(c[i].coeffs.len(), LM08_N);
        for coeff in c[i].coeffs.iter_mut() { *coeff = F::ZERO; }
    }
    // ring elements in frequency domain are multiplied coefficient-wise
    for i in 0..rows_a {
        for j in 0..cols_b {
            for k in 0..cols_a {
                // elementwise mul
                for l in 0..LM08_N {
                    c[i * cols_b + j].coeffs[l] += a[i * cols_a + k].coeffs[l] * b[k * cols_b + j].coeffs[l];
                }
            }
        }
    }
}

/// message vector size is R^2, requiring N*2 total ring coefficents
/// m [m1, 1] \in R^2, m1 has inf norm of at most 1, one-norm at most W
pub fn example_message_valid_norm(rng: &mut impl Rng) -> Vec<RingElement<F>> {

    // ring elm one-norm of at most W, infinity norm at most 1
    let mut buf = vec![F::ZERO; LM08_N];
    for _ in 0..LM08_W { buf[rng.random_range(0..LM08_N)] = F::ONE; }

    let msg = vec![RingElement::new(buf), RingElement::one()];
    for elm in msg.iter() {
        assert_eq!(infinity_norm(&elm.coeffs), F::ONE);
        assert!(one_norm(&elm.coeffs).0 <= LM08_W);
    }

    msg
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::{SeedableRng, rngs::StdRng};

    #[test]
    fn test_lm08_valid() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut lm08 = LM08::new(&mut rng);
        lm08.key_gen(&mut rng);
        let msg = example_message_valid_norm(&mut rng);
        let signature = lm08.sign(&msg);
        lm08.verify(&msg, &signature, &lm08.k_hat_freq.clone().unwrap());
    }

    #[test]
    #[should_panic]
    fn test_lm08_invalid_message_norm() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut lm08 = LM08::new(&mut rng);
        lm08.key_gen(&mut rng);

        // this message is far over the norm bound
        let msg = vec![RingElement::random(&mut rng), RingElement::random(&mut rng)];

        let signature = lm08.sign(&msg);
        lm08.verify(&msg, &signature, &lm08.k_hat_freq.clone().unwrap());
    }

    #[test]
    #[should_panic]
    fn test_lm08_incorrect_public_key() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut lm08 = LM08::new(&mut rng);
        lm08.key_gen(&mut rng);
        let msg = example_message_valid_norm(&mut rng);

        let signature = lm08.sign(&msg);

        // incorrect pub key
        let mut incorrect_public_key = lm08.k_hat_freq.clone().unwrap();
        for elm in incorrect_public_key.iter_mut() {
            *elm = RingElement::random(&mut rng);
        }

        lm08.verify(&msg, &signature, &incorrect_public_key);
    }

    #[test]
    fn test_lm08_secret_key_inf_norm_bounds() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let mut lm08 = LM08::new(&mut rng);
        lm08.key_gen(&mut rng);

        for elm in lm08.k1_freq.unwrap().iter() {
            let mut coeffs = elm.coeffs.clone();
            negacyclic_intt(&mut coeffs);
            assert!(infinity_norm(&coeffs).0 <= LM08_K1_MAX);
        }
        for elm in lm08.k2_freq.unwrap().iter() {
            let mut coeffs = elm.coeffs.clone();
            negacyclic_intt(&mut coeffs);
            assert!(infinity_norm(&coeffs).0 <= LM08_K2_MAX);
        }
    }

    #[test]
    fn test_negacyclic_ntt_intt_roundtrip() {
        let mut rng = StdRng::seed_from_u64(0u64);

        let ring_elm_original = RingElement::random(&mut rng);
        let mut ring_elm_ntt_intt = ring_elm_original.clone();

        negacyclic_ntt(&mut ring_elm_ntt_intt.coeffs);
        negacyclic_intt(&mut ring_elm_ntt_intt.coeffs);

        assert_eq!(ring_elm_original, ring_elm_ntt_intt);
    }

    #[test]
    fn test_omega_2n_squared() {
        // a primitive 2n-th root of unity squared is an n-th root of unity
        assert_eq!(OMEGA_N, OMEGA_2N * OMEGA_2N);
    }
}