"""OpenAI Codex. Energy overlap of lower diagonal and transfer certificates."""
from price_tilt_cross import intersection

diagonal={19, 40, 505, 879, 1199, 2219, 2898, 3059, 3438}
diffuse={91, 111, 121, 230, 278, 288, 385, 406, 470, 575, 597, 603, 604, 645, 664,
         667, 702, 708, 735, 765, 810, 903, 931, 1099, 1157, 1163, 1189,
         1278, 1290, 1297, 1512, 1573, 1599, 1602, 1619, 1646, 1800, 1954,
         2046, 2051, 2190, 2206, 2207, 2214, 2254, 2257, 2261, 2265, 2269,
         2278, 2319, 2338, 2349, 2387, 2391, 2475, 2542, 2681, 2799, 2800,
         2801, 2833, 2836, 2871, 2906, 2995, 3029, 3053, 3110, 3118, 3167,
         3181, 3198, 3209, 3213, 3216, 3350, 3424, 3437, 3440, 3489, 3516,
         3568, 3569, 3601, 3705, 3767, 3770}

if __name__=='__main__':
    assert __debug__ and len(diagonal)==9 and len(diffuse)==88 and not diagonal&diffuse
    passed=intersection(diagonal|diffuse)
    print('PASS',len(diagonal&passed),len(diffuse&passed),2183-len(passed))
    print('overlap',sorted((diagonal|diffuse)-passed))
