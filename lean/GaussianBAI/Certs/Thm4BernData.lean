module

public import GaussianBAI.Bernstein

/-! # Exact 2D Bernstein certificate data for Theorem 4 Case 4b (Subdomains I & II) -/

@[expose] public section
namespace GaussianBAI.Certs.Thm4
open GaussianBAI.Bernstein

def P_negH_I_0_1 : List (List ℤ) :=
  [
    [1360, 0, -80],
    [216, 0, -68],
    [-88, 0, -8],
    [6, 0, 3]
  ]

def B_negH_I_0_1 : List (List ℤ) :=
  [
    [1360, 2720, 1280],
    [4296, 8592, 3988],
    [4424, 8848, 4040],
    [1494, 2988, 1341]
  ]

theorem cert_negH_I_0_1 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_0_1 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_0_1) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_0_2 : List (List ℤ) :=
  [
    [960, 400, -80],
    [16, 200, -68],
    [-88, 0, -8],
    [6, 0, 3]
  ]

def B_negH_I_0_2 : List (List ℤ) :=
  [
    [960, 2320, 1280],
    [2896, 7192, 3988],
    [2824, 7248, 4040],
    [894, 2388, 1341]
  ]

theorem cert_negH_I_0_2 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_0_2 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_0_2) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_0_3 : List (List ℤ) :=
  [
    [960, -400, -80],
    [16, -200, -68],
    [-88, 0, -8],
    [6, 0, 3]
  ]

def B_negH_I_0_3 : List (List ℤ) :=
  [
    [960, 1520, 480],
    [2896, 4392, 1188],
    [2824, 4048, 840],
    [894, 1188, 141]
  ]

theorem cert_negH_I_0_3 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_0_3 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_0_3) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_1_0 : List (List ℤ) :=
  [
    [1360, 0, -80],
    [616, 0, -68],
    [-88, 0, -8],
    [6, 0, 3]
  ]

def B_negH_I_1_0 : List (List ℤ) :=
  [
    [1360, 2720, 1280],
    [4696, 9392, 4388],
    [5224, 10448, 4840],
    [1894, 3788, 1741]
  ]

theorem cert_negH_I_1_0 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_1_0 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_1_0) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_1_2 : List (List ℤ) :=
  [
    [960, 400, -80],
    [16, 200, -68],
    [-88, 0, -8],
    [6, 0, 3]
  ]

def B_negH_I_1_2 : List (List ℤ) :=
  [
    [960, 2320, 1280],
    [2896, 7192, 3988],
    [2824, 7248, 4040],
    [894, 2388, 1341]
  ]

theorem cert_negH_I_1_2 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_1_2 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_1_2) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_1_3 : List (List ℤ) :=
  [
    [960, -400, -80],
    [16, -200, -68],
    [-88, 0, -8],
    [6, 0, 3]
  ]

def B_negH_I_1_3 : List (List ℤ) :=
  [
    [960, 1520, 480],
    [2896, 4392, 1188],
    [2824, 4048, 840],
    [894, 1188, 141]
  ]

theorem cert_negH_I_1_3 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_1_3 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_1_3) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_2_0 : List (List ℤ) :=
  [
    [960, 400, -80],
    [-24, 140, -68],
    [-28, -30, -8],
    [6, 0, 3]
  ]

def B_negH_I_2_0 : List (List ℤ) :=
  [
    [960, 2320, 1280],
    [2856, 7052, 3888],
    [2804, 7058, 3870],
    [914, 2338, 1271]
  ]

theorem cert_negH_I_2_0 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_2_0 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_2_0) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_2_1 : List (List ℤ) :=
  [
    [960, 400, -80],
    [-424, 140, -68],
    [-28, -30, -8],
    [6, 0, 3]
  ]

def B_negH_I_2_1 : List (List ℤ) :=
  [
    [960, 2320, 1280],
    [2456, 6252, 3488],
    [2004, 5458, 3070],
    [514, 1538, 871]
  ]

theorem cert_negH_I_2_1 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_2_1 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_2_1) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_I_3_0 : List (List ℤ) :=
  [
    [960, -400, -80],
    [-24, -140, -68],
    [-28, 30, -8],
    [6, 0, 3]
  ]

def B_negH_I_3_0 : List (List ℤ) :=
  [
    [960, 1520, 480],
    [2856, 4372, 1208],
    [2804, 4158, 970],
    [914, 1318, 251]
  ]

theorem cert_negH_I_3_0 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_I_3_0 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_I_3_0) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_0_1 : List (List ℤ) :=
  [
    [1494, 0, -153],
    [58, 0, 129],
    [-70, 0, -35],
    [6, 0, 3]
  ]

def B_negH_II_0_1 : List (List ℤ) :=
  [
    [1494, 2988, 1341],
    [4540, 9080, 4210],
    [4528, 9056, 4292],
    [1488, 2976, 1432]
  ]

theorem cert_negH_II_0_1 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_0_1 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_0_1) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_0_2 : List (List ℤ) :=
  [
    [894, 600, -153],
    [-142, -200, 129],
    [-70, 0, -35],
    [6, 0, 3]
  ]

def B_negH_II_0_2 : List (List ℤ) :=
  [
    [894, 2388, 1341],
    [2540, 6680, 3810],
    [2328, 6056, 3492],
    [688, 1776, 1032]
  ]

theorem cert_negH_II_0_2 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_0_2 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_0_2) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_0_3 : List (List ℤ) :=
  [
    [894, -600, -153],
    [-142, 200, 129],
    [-70, 0, -35],
    [6, 0, 3]
  ]

def B_negH_II_0_3 : List (List ℤ) :=
  [
    [894, 1188, 141],
    [2540, 3480, 610],
    [2328, 3256, 692],
    [688, 976, 232]
  ]

theorem cert_negH_II_0_3 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_0_3 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_0_3) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_1_0 : List (List ℤ) :=
  [
    [1894, 0, -153],
    [458, 0, 129],
    [-70, 0, -35],
    [6, 0, 3]
  ]

def B_negH_II_1_0 : List (List ℤ) :=
  [
    [1894, 3788, 1741],
    [6140, 12280, 5810],
    [6528, 13056, 6292],
    [2288, 4576, 2232]
  ]

theorem cert_negH_II_1_0 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_1_0 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_1_0) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_1_2 : List (List ℤ) :=
  [
    [894, 600, -153],
    [-142, -200, 129],
    [-70, 0, -35],
    [6, 0, 3]
  ]

def B_negH_II_1_2 : List (List ℤ) :=
  [
    [894, 2388, 1341],
    [2540, 6680, 3810],
    [2328, 6056, 3492],
    [688, 1776, 1032]
  ]

theorem cert_negH_II_1_2 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_1_2 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_1_2) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_1_3 : List (List ℤ) :=
  [
    [894, -600, -153],
    [-142, 200, 129],
    [-70, 0, -35],
    [6, 0, 3]
  ]

def B_negH_II_1_3 : List (List ℤ) :=
  [
    [894, 1188, 141],
    [2540, 3480, 610],
    [2328, 3256, 692],
    [688, 976, 232]
  ]

theorem cert_negH_II_1_3 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_1_3 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_1_3) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_2_0 : List (List ℤ) :=
  [
    [914, 510, -153],
    [-62, -260, 129],
    [-10, 30, -35],
    [6, 0, 3]
  ]

def B_negH_II_2_0 : List (List ℤ) :=
  [
    [914, 2338, 1271],
    [2680, 6630, 3620],
    [2608, 6256, 3412],
    [848, 1976, 1072]
  ]

theorem cert_negH_II_2_0 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_2_0 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_2_0) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_2_1 : List (List ℤ) :=
  [
    [514, 510, -153],
    [-462, -260, 129],
    [-10, 30, -35],
    [6, 0, 3]
  ]

def B_negH_II_2_1 : List (List ℤ) :=
  [
    [514, 1538, 871],
    [1080, 3430, 2020],
    [608, 2256, 1412],
    [48, 376, 272]
  ]

theorem cert_negH_II_2_1 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_2_1 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_2_1) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_negH_II_3_0 : List (List ℤ) :=
  [
    [914, -510, -153],
    [-62, 260, 129],
    [-10, -30, -35],
    [6, 0, 3]
  ]

def B_negH_II_3_0 : List (List ℤ) :=
  [
    [914, 1318, 251],
    [2680, 4090, 1080],
    [2608, 4176, 1332],
    [848, 1416, 512]
  ]

theorem cert_negH_II_3_0 {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_negH_II_3_0 u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_negH_II_3_0) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_A1_slack : List (List ℤ) :=
  [
    [560, 0, -80],
    [-524, 180, -68],
    [-28, -30, -8],
    [6, 0, 3]
  ]

def B_A1_slack : List (List ℤ) :=
  [
    [560, 1120, 480],
    [1156, 2492, 1028],
    [604, 1538, 550],
    [14, 178, 11]
  ]

theorem cert_A1_slack {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_A1_slack u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_A1_slack) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_B1_slack : List (List ℤ) :=
  [
    [960, -400, -80],
    [-424, 20, -68],
    [-28, 30, -8],
    [6, 0, 3]
  ]

def B_B1_slack : List (List ℤ) :=
  [
    [960, 1520, 480],
    [2456, 3732, 968],
    [2004, 2878, 490],
    [514, 678, 11]
  ]

theorem cert_B1_slack {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_B1_slack u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_B1_slack) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_A2_pos : List (List ℤ) :=
  [
    [86, 90, 153],
    [662, 60, -129],
    [10, -30, 35],
    [-6, 0, -3]
  ]

def B_A2_pos : List (List ℤ) :=
  [
    [86, 262, 329],
    [920, 2170, 1580],
    [1592, 3544, 2188],
    [752, 1624, 928]
  ]

theorem cert_A2_pos {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_A2_pos u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_A2_pos) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_B2_slack : List (List ℤ) :=
  [
    [514, -350, -153],
    [-462, 420, 129],
    [-10, -30, -35],
    [6, 0, 3]
  ]

def B_B2_slack : List (List ℤ) :=
  [
    [514, 678, 11],
    [1080, 1530, 120],
    [608, 976, 132],
    [48, 136, 32]
  ]

theorem cert_B2_slack {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_B2_slack u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_B2_slack) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_main_I : List (List ℤ) :=
  [
    [4480000, 0, 92160000, 0, 5760000],
    [6816000, 0, 191808000, 0, 8928000],
    [-23212800, -8640000, 69379200, 230400, 3614400],
    [15395040, 5760000, -2196960, 199680, -507120],
    [-375840, -1461600, -8076216, 59904, -461184],
    [-828360, 172800, 817848, 12864, 10632],
    [124335, -8100, 46494, 1584, 17460],
    [-4860, 0, -4860, -216, -1431]
  ]

def B_main_I : List (List ℤ) :=
  [
    [4480000, 17920000, 119040000, 202240000, 102400000],
    [38176000, 152704000, 1065984000, 1826560000, 924352000],
    [111763200, 438412800, 3800246400, 6732537600, 3437083200],
    [158371040, 596044160, 7285325280, 13417353920, 6922786640],
    [122196320, 423963680, 8277401064, 15774858992, 8213039624],
    [54606360, 162373440, 5629161600, 10993322976, 5758536816],
    [15112255, 36241720, 2129581332, 4213044268, 2213179093],
    [2393515, 5397160, 345763896, 685414588, 360015094]
  ]

theorem cert_main_I {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_main_I u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_main_I) (by decide) (by decide) hu0 hu1 hv0 hv1

def P_main_II : List (List ℤ) :=
  [
    [1018363036, -832901400, 139013406576, -459411300, 5559215679],
    [-1602474648, -6596265960, -76201272048, 2865057420, -12002349762],
    [-2123009172, -1108136160, -28362891492, 1386816720, 9372454347],
    [12313249632, 3027273120, 18114112512, -1289251440, -3500477352],
    [-4322111112, -1264597200, -1316152272, 435196200, 585146142],
    [229996656, 325841040, -579612384, -167261880, 19219044],
    [84057336, -39247200, 99205416, 39963600, -28423026],
    [-12026016, -1127520, -556416, -5531760, 5655096],
    [148716, 573480, -964224, 432540, -555741],
    [60264, -29160, 89424, -14580, 29646],
    [-2916, 0, -2916, 0, -729]
  ]

def B_main_II : List (List ℤ) :=
  [
    [1018363036, 6295639852, 155401621932, 717756806840, 1412840314499, 1412947347753, 712038167569, 144298672591],
    [9599518748, 51438449876, 1559987005836, 7362152970340, 14590676687047, 14628995443029, 7376071745117, 1493748093503],
    [37862211328, 152155106536, 6973185951036, 33913550323040, 67835372335112, 68269454417304, 34468958526172, 6980219176768],
    [89124708864, 182666310528, 18495381908988, 92920596515700, 187720544832756, 189723498722172, 95962964365056, 19441254267264],
    [161518399872, 47280107904, 32744598428544, 168899182267680, 344147451834288, 349175930960976, 176936295195408, 35867470521552],
    [270377484672, 105779964864, 41293598905824, 214817193732960, 439726425442368, 447303330692736, 226970202857568, 46034300299872],
    [399402638976, 754020400512, 38567788572672, 196128192007680, 400477240929984, 407417605881408, 206805618070464, 41950231922496],
    [446552765952, 1498509360384, 27125604620544, 129327194365440, 260664147153408, 264185289152256, 133924078003968, 27149389665792],
    [341060814336, 1496748421632, 14186511570432, 60743023150080, 119193667206144, 119699029198848, 60449656356864, 12232095177216],
    [165695807488, 840033381376, 5228052036096, 19463596966400, 36592552401152, 36155707002624, 18128214122752, 3655177017088],
    [46074109952, 254542936064, 1204283280384, 3843852359680, 6812407886848, 6566354574336, 3254217371648, 652232778752],
    [5586251776, 32615145472, 129144947712, 354822364160, 584633990144, 544501367808, 265252593664, 52678905856]
  ]

theorem cert_main_II {u v : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    0 ≤ evalPoly2D P_main_II u v :=
  evalPoly2D_nonneg_of_bern2D (B := B_main_II) (by decide) (by decide) hu0 hu1 hv0 hv1

end GaussianBAI.Certs.Thm4
